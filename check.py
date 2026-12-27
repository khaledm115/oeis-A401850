"""Reproduce the counts by two independent enumerations. Python 3.9+."""
from math import gcd, isqrt
from collections import Counter
import sys


def sphere(t):
    m = isqrt(t)
    for x in range(-m, m + 1):
        r = isqrt(t - x*x)
        for y in range(-r, r+1):
            t0 = t - x*x - y*y
            z = isqrt(t0)
            if z*z == t0:
                yield (x, y, z)
                if z:
                    yield (x, y, -z)


def count(n):
    # Lexicographic order selects the unique ordering u < v < w.
    points = sorted(sphere(2*n))
    seen = set(points)
    total = 0
    for i, (x, y, z) in enumerate(points):
        for v in points[i+1:]:
            w = (-x-v[0], -y-v[1], -z-v[2])
            if v < w and w in seen:
                total += 1
    return total


def test(limit):
    m = isqrt(2*limit)
    r = Counter(x*x+x*y+y*y for x in range(-m, m+1) for y in range(-m, m+1))
    planes = {d: sum(gcd(*p) == 1 for p in sphere(3*d*d)) // 2
              for d in range(1, isqrt(limit)+1)}
    squarefree = 0
    for n in range(1, limit+1):
        a = count(n)
        if all(n % (i*i) for i in range(2, isqrt(n)+1)):
            assert 3*a == 4*r[n], (n, a, r[n])
            squarefree += 1
        b = sum(h*r[n//(d*d)] for d,h in planes.items() if n % (d*d) == 0)
        assert 3*a == b, (n, a, b)
        assert (a > 0) == (r[n] > 0)
    print(f"Checked n = 1..{limit}, including {squarefree} squarefree indices.")


if __name__ == "__main__":
    test(int(sys.argv[1]) if len(sys.argv)>1 else 500)
