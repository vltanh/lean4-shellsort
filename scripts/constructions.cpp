// c++ -O3 -std=c++17 constructions.cpp -o verify && ./verify
// Self-contained finite checks for the Shellsort paper. No input files.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using ll = int64_t;
void check(bool ok) {
  if (!ok)
    throw logic_error("Check failed");
}

// Input array consists of L[0..d], R[0..d]. Output is the swap
// indicator at the final comparator of the triangular array.
bool triangle(const int *a, int d) {
  int b[32];
  copy_n(a, 2 * d + 2, b);
  for (int s = 0; s < d; ++s)
    for (int k = s; k <= d; ++k) {
      int &x = b[k], &y = b[d + 1 + k - s];
      if (x > y)
        swap(x, y);
    }
  return b[d] > b[d + 1];
}
// Test the parenthesis criterion on a zero-based permutation.
bool dyck(const int *a, int d) {
  if (a[d] <= d || a[d + 1] > d)
    return false;
  int height = 0;
  for (int k = 0; k < d; ++k) {
    height -= (a[k] > d);
    if (height < 0)
      return false;
    height += (a[d + 2 + k] <= d);
  }
  return height == 0;
}
void exhaustive() {
  cout << "d permutations final_swaps probability\n";
  for (int d = 0; d <= 4; ++d) {
    vector<int> a(2 * d + 2);
    iota(a.begin(), a.end(), 0);
    ll total = 0, hit = 0;
    do {
      bool e = triangle(a.data(), d);
      check(e == dyck(a.data(), d));
      hit += e;
      ++total;
    } while (next_permutation(a.begin(), a.end()));
    check(hit * (4 * d + 2) == total);
    cout << d << " " << total << " " << hit << " 1/" << 4 * d + 2 << "\n";
  }
}
// An ordinary gap pass counts key-to-key comparisons and successful shifts.
struct Cost {
  ll c = 0, x = 0;
};
Cost pass(vector<int> &a, int h) {
  Cost z;
  for (int i = h; i < int(a.size()); ++i) {
    int key = a[i], j = i;
    while (j >= h) {
      ++z.c;
      if (a[j - h] < key)
        break;
      ++z.x;
      a[j] = a[j - h];
      j -= h;
    }
    a[j] = key;
  }
  return z;
}
vector<int> pratt(int n, int cap) {
  set<int, greater<int>> s;
  for (ll x = 1; x < n; x *= 2)
    for (ll y = x; y < n; y *= 3)
      if (y < cap)
        s.insert(int(y));
  return {s.begin(), s.end()};
}
// Recreate each triangular comparison in actual passes. Also count shifts at the boundaries.
void full_width(mt19937_64 &g) {
  ll checked = 0;
  int trials = 0;
  for (int m : {7, 12, 23, 48, 97, 201, 1024}) {
    int n = 2 * m, count = min(15, (m + 2) / 3);
    auto tail = pratt(n, (n + 3) / 4);
    vector<int> a(n);
    iota(a.begin(), a.end(), 0);
    for (int z = 0; z < 100; ++z) {
      ++trials;
      shuffle(a.begin(), a.end(), g);
      const auto initial = a;
      for (int d = 0; d < count; ++d) {
        ll core = 0;
        for (int i = 2 * d; i < m - d; ++i) {
          int b[32];
          copy_n(initial.begin() + i - d, d + 1, b);
          copy_n(initial.begin() + m + i - d, d + 1, b + d + 1);
          bool observed = a[i] > a[m + i - d];
          check(observed == triangle(b, d));
          ++checked;
          core += observed;
        }
        auto cost = pass(a, m - d);
        check(cost.c >= m + d && cost.c <= m + 3 * d);
        check(cost.x >= core && cost.x <= core + 6 * d);
      }
      for (int h : tail) {
        auto cost = pass(a, h);
        for (int k = h; k < n; ++k)
          check(a[k - h] < a[k]);
        check(cost.c <= 6 * n);
      }
      check(is_sorted(a.begin(), a.end()));
    }
  }
  cout << "Full-width runs " << trials << ", central comparisons checked " << checked << "\n";
}
// An explicit short-pass prefix with the truncated Pratt tail.
void large_gaps(mt19937_64 &g) {
  cout << "n prefix tail comparisons n_times_total_passes\n";
  for (int k : {8, 10, 12, 14, 16, 18, 20}) {
    int n = 1 << k, r = 1 << (k / 2);
    auto tail = pratt(n, (n + 3) / 4);
    check(tail.front() < n - r);
    vector<int> a(n);
    iota(a.begin(), a.end(), 0);
    shuffle(a.begin(), a.end(), g);
    ll c = 0;
    for (int j = 1; j <= r; ++j) {
      auto z = pass(a, n - j);
      check(z.c == j);
      c += z.c;
    }
    check(c == ll(r) * (r + 1) / 2);
    for (int h : tail) {
      auto z = pass(a, h);
      check(z.c <= 6 * n);
      c += z.c;
    }
    check(is_sorted(a.begin(), a.end()));
    cout << n << " " << r << " " << tail.size() << " " << c << " " << ll(n) * (r + tail.size())
         << "\n";
  }
}
// Auxiliary displacement claims in the 2018 proof.  Minimize the
// number of same-sign steps by independent dynamic programming.
void displacements() {
  for (int k = 4; k <= 1024; ++k) {
    const int n = 4 * k, g = 2 * k - 2;
    const vector<int> gaps = {g, k, 1};
    vector<int> a(n), m(n, n);
    iota(a.begin(), a.end(), 0);
    m[0] = 0;
    for (int j = 1; j < n; ++j)
      for (int h : gaps)
        if (j >= h)
          m[j] = min(m[j], m[j - h] + 1);
    check(m[2 * k] == 2);
    for (int h : gaps)
      if (h != k)
        check(m[2 * k - h] > 1);
    a[0] = g;
    a[k] = 0;
    a[g] = k;
    ll N = 0, X = 0;
    for (int i = 0; i < n; ++i)
      N += m[abs(a[i] - i)];
    for (int h : gaps)
      X += pass(a, h).x;
    check(is_sorted(a.begin(), a.end()) && N == k && X == 2);
  }
  cout << "Same-sign displacement checks passed for k=4,...,1024.\n";
}
// Supplemental finite check of the marking argument. Here a set bit
// denotes a small item. Use a fixed chain sorting network with no early exits.
void marks() {
  ll cases = 0;
  for (int n = 2; n <= 10; ++n)
    for (int b = 1; b <= n; ++b)
      for (int gaps = 0; gaps < (1 << (n - b)); ++gaps) {
        vector<int> mark(1 << n);
        for (int input = 0; input < (1 << n); ++input) {
          ++cases;
          int bits = input;
          for (int h = n - 1; h >= b; --h)
            if (gaps & (1 << (h - b)))
              for (int i = h; i < n; ++i)
                for (int j = i; j >= h; j -= h)
                  if (bits & (1 << j)) {
                    if (j - h < b)
                      mark[input] |= 1 << (j - h);
                    if (!(bits & (1 << (j - h))))
                      bits ^= (1 << j) | (1 << (j - h));
                  }
          check((mark[input] & ~bits) == 0);
          for (int k = 0; k < b; ++k)
            if (input & (1 << k))
              check(((mark[input] ^ mark[input ^ (1 << k)]) & (1 << k)) == 0);
        }
      }
  cout << "Marking argument cases checked " << cases << "\n";
}
int main() {
  mt19937_64 rng(58173);
  exhaustive();
  full_width(rng);
  large_gaps(rng);
  displacements();
  marks();
  cout << "All checks passed.\n";
}
