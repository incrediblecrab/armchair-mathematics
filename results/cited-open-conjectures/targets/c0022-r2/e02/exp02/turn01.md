```python
from collections import Counter, defaultdict
from fractions import Fraction

# Bit j is the coefficient of x^j, for both g and quotient vertices.
def remainder(f, g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length() - g.bit_length())
    return f

def layers_and_array(G, size):
    dist = [-1] * size
    dist[0] = 0
    queue = [0]
    for v in queue:
        for s in G:
            t = v ^ s
            if dist[t] == -1:
                dist[t] = dist[v] + 1
                queue.append(t)
    assert len(queue) == size
    d = max(dist)
    triples = [None] * (d + 1)
    for v, i in enumerate(dist):
        counts = [0, 0, 0]  # c_i, a_i, b_i
        for s in G:
            counts[dist[v ^ s] - i + 1] += 1
        triple = tuple(counts)
        if triples[i] is None:
            triples[i] = triple
        elif triples[i] != triple:
            return dist, d, None
    return dist, d, triples

def bit(t, v):
    return (t & v).bit_count() & 1

for n in (15, 21, 23, 31):
    stats = Counter()
    simple_d = Counter()
    regular_d = Counter()
    certificates = defaultdict(list)
    for m in range(5, 14):
        # Every divisor has constant coefficient 1.
        for g in range((1 << m) + 1, 1 << (m + 1), 2):
            if remainder((1 << n) | 1, g):
                continue
            stats["divisors"] += 1
            G = [remainder(1 << j, g) for j in range(n)]
            if 0 in G or len(set(G)) != n:
                stats["skipped"] += 1
                continue
            dist, d, triples = layers_and_array(G, 1 << m)
            simple_d[d] += 1
            if triples is None:
                continue
            regular_d[d] += 1
            if d < 5:
                continue

            w, ell = min((sum(bit(t, s) for s in G), t)
                         for t in range(1, 1 << m))
            theta = n - 2*w
            K = [0] * (d + 1)
            N = [0] * (d + 1)
            for v, i in enumerate(dist):
                K[i] += 1
                N[i] += bit(ell, v)
            assert K[1] == n and N[1] == w and min(N[1:]) > 0
            u = [Fraction(k - 2*z, k) for k, z in zip(K, N)]
            for i, (c, a, b) in enumerate(triples):
                assert theta*u[i] == (c*u[i-1] if c else 0) + a*u[i] + (
                    b*u[i+1] if b else 0)

            T = [Fraction(i*i*w*K[i], n*N[i]) for i in range(1, d+1)]
            eligible = range(d//2 + 1, d+1)
            winners = tuple(i for i in eligible
                            if T[i-1] == max(T[j-1] for j in eligible))
            hits = tuple(i for i in eligible if i < d-1 and all(
                i*i*N[e]*K[i] > e*e*N[i]*K[e] for e in (d-1, d)))
            assert bool(hits) == all(i < d-1 for i in winners)
            if n == 15 and g == (1 | (1 << 5) | (1 << 10)):
                assert T == list(range(1, 6))
                stats["H(5,4) control"] += 1

            key = (d, w, theta, tuple(b for c,a,b in triples[:-1]),
                   tuple(c for c,a,b in triples[1:]), tuple(K), tuple(N),
                   tuple(map(str, T)), winners, hits)
            certificates[key].append((hex(g), hex(ell)))

    print("n =", n, "counts =", dict(stats),
          "simple by diameter =", sorted(simple_d.items()),
          "distance-regular by diameter =", sorted(regular_d.items()))
    for (d,w,theta,B,C,K,N,T,winners,hits), objects in certificates.items():
        print("  (g,ell) =", objects, "d =", d, "w =", w, "theta1 =", theta,
              "\n  b =", B, "c =", C, "|L_i| =", K, "N_i =", N,
              "\n  scores (1..d) =", T, "eligible winners =", winners,
              "strict interior hits =", hits)
```
