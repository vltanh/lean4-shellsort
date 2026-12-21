"""Check the statement copies, audit coverage, result tables and local links."""

import json
import re
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def require(test, message):
    if not test:
        raise SystemExit(message)


def statements(text):
    body = text.split("\nnamespace ShellsortChallenge\n", 1)[1]
    return re.findall(r"^theorem (\w+)(.*? :=)\n  ", body, re.MULTILINE | re.DOTALL)


def check_statements():
    config = json.loads(read("Palomar/comparator.json"))
    challenge = read("Palomar/Challenge.lean")
    solution = read("Palomar/Solution.lean")
    defs = read("Shellsort/Defs.lean")
    require(
        challenge.split("/-!", 1)[0] == defs.split("/-!", 1)[0],
        "Challenge and library definition imports differ",
    )
    shared = defs[defs.index("@[expose]") :].strip()
    require(
        challenge[challenge.index("@[expose]") :]
        .split("\nnamespace ShellsortChallenge")[0]
        .strip()
        == shared,
        "The definitions in the Challenge differ from Shellsort/Defs.lean",
    )
    declarations = statements(challenge)
    require(
        declarations == statements(solution), "Challenge and Solution statements differ"
    )
    names = [f"ShellsortChallenge.{name}" for name, _ in declarations]
    require(
        names and names == config["theorem_names"], "Comparator theorem list differs"
    )
    require(
        names
        == re.findall(
            r"^\s+lean: (\S+)$", read("Palomar/formalization.yaml"), re.MULTILINE
        ),
        "The metadata alignment differs from the compared declarations",
    )
    for role in ("challenge", "solution"):
        module = config[f"{role}_module"]
        require(module == f"Palomar.{role.title()}", f"Unexpected module {module}")
    for page in ("README.md", "docs/results.md"):
        text = read(page)
        for name, _ in declarations:
            require(f"`{name}`" in text, f"{page} omits {name}")


def check_audit():
    modules = {"Shellsort", "Palomar.Solution"}
    for path in (ROOT / "Shellsort").rglob("*.lean"):
        modules.add(".".join(path.relative_to(ROOT).with_suffix("").parts))
    imports = set(
        re.findall(r"^import all (\S+)$", read("scripts/Audit.lean"), re.MULTILINE)
    )
    require(modules == imports, f"Audit import mismatch {sorted(modules ^ imports)}")


def check_links():
    for page in [ROOT / "README.md", *(ROOT / "docs").rglob("*.md")]:
        for target in re.findall(r"\]\(([^)\s]+)\)", page.read_text(encoding="utf-8")):
            url = urlsplit(target)
            if url.scheme:
                continue
            file = (page.parent / unquote(url.path)).resolve() if url.path else page
            require(
                file.is_relative_to(ROOT) and file.exists(), f"{page} links to {target}"
            )
    paper = ROOT / "docs/paper"
    inputs = set(re.findall(r"\\input\{([^}]+)\}", read("docs/paper/main.tex")))
    sources = {
        path.relative_to(paper).with_suffix("").as_posix()
        for path in paper.rglob("*.tex")
        if path != paper / "main.tex"
    }
    require(inputs == sources, f"Manuscript input mismatch {sorted(inputs ^ sources)}")


if __name__ == "__main__":
    check_statements()
    check_audit()
    check_links()
    print(
        "Statements, metadata, audit imports, manuscript sources and local links agree."
    )
