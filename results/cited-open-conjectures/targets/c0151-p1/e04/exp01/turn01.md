```python
import itertools
from collections import Counter
import numpy as np

rng = np.random.default_rng(150403)
k = 15
v = np.arange(k)
A = ((v[:, None] - v) % k >= 4) & ((v[:, None] - v) % k <= 11)
A = A.astype(np.int64)
i, j = np.triu_indices(k)
mult = np.where(i == j, 1, 2)
common = (A[i] * A[j]).T.copy()
tri_factor = mult * A[i, j]
stats = {}
examples = {}

def test(label, X):
    X = np.asarray(X, dtype=np.int64)
    s = stats.setdefault(label, Counter())
    n = X.sum(axis=1)
    assert np.all((n > 0) & (n <= 650))
    incidence = X * (X @ A)
    P = incidence.sum(axis=1)  # tr((A diag X)^2) = 2m, before normalization
    e = incidence + np.roll(incidence, -1, axis=1) + np.roll(incidence, -2, axis=1)
    n2 = n*n
    F = 4*n2[:, None]*(4*n2[:, None] - 6*P[:, None] - 6*e) + 81*e*e
    best = F.max(axis=1)
    c = X @ common
    pair = X[:, i]*X[:, j]
    t3 = (pair*c) @ tri_factor
    t4 = (pair*c*c) @ mult
    triangle = t3 > 0
    hard = triangle & (9*P > 4*n2)
    s["tested"] += len(X)
    s["omega3"] += int(triangle.sum())
    s["omega3_high_p"] += int(hard.sum())
    s["all_cuts_fail"] += int(np.sum(triangle & (best < 0)))
    s["best_cut_tight"] += int(np.sum(triangle & (best == 0)))
    for h in np.flatnonzero(hard):
        N, p, a, b = map(int, (n[h], P[h], t3[h], t4[h]))
        # Rayleigh on sqrt(X) gives rho >= p/N in the unnormalized quotient.
        # Clear 9*N^6 in the proposed moment slack using Python integers.
        ell = max(0, p**3 - a*N**3)
        slack = 9*ell**2 - (9*p-4*N*N)*(b*N**4-p**4)*N*N
        if slack >= 0:
            s["moment_pass_at_mean_degree"] += 1
        else:
            s["moment_unresolved_at_mean_degree"] += 1
            if best[h] < 0:
                s["joint_unresolved"] += 1
                if len(examples) < 10:
                    x = tuple(map(int, X[h]))
                    examples[x] = (N, p, a, b, int(best[h]), slack)

def ternary_bracelets():
    word = [0]*16
    def visit(t, p):
        if t == 16:
            if 15 % p == 0:
                x = tuple(word[1:])
                rev = x[::-1]
                if all(x <= rev[h:]+rev[:h] for h in range(15)):
                    yield x
            return
        word[t] = word[t-p]
        yield from visit(t+1, p)
        for z in range(word[t-p]+1, 3):
            word[t] = z
            yield from visit(t+1, t)
    yield from visit(1, 1)

it = ternary_bracelets()
while batch := list(itertools.islice(it, 1024)):
    X = np.array(batch, dtype=np.int64)
    Y = X[X.any(axis=1)]
    if len(Y):
        test("all {0,1,2} up to dihedral symmetry", Y)
    test("all {1,2,3} up to dihedral symmetry", X+1)

def integerize(W):
    W = W / W.sum(axis=1, keepdims=True)
    return np.rint(600*W).astype(np.int64)

for _ in range(100):
    b = 512
    alpha = rng.choice([0.08, 0.25, 0.7, 2., 8.], size=(b, 1))
    W = rng.gamma(alpha, size=(b, 15))
    test("unrestricted interior", 1+integerize(W))
    mask = rng.random((b, 15)) < rng.uniform(.12, .95, (b, 1))
    mask[np.arange(b), rng.integers(15, size=b)] = True
    test("random boundary supports", integerize(W*mask))

    # Three arcs separated by three empty cells each give a complete
    # tripartite core. Vary all internal weights, then perturb off the core.
    for lengths in [(4,1,1), (3,2,1), (2,2,2)]:
        W = np.zeros((b, 15))
        pos = 0
        masses = np.exp(rng.normal(size=(b,3))*rng.uniform(0,.35,(b,1)))
        masses /= masses.sum(axis=1, keepdims=True)
        for h, length in enumerate(lengths):
            z = rng.gamma(.6, size=(b,length))
            W[:, pos:pos+length] = masses[:, h:h+1]*z/z.sum(axis=1, keepdims=True)
            pos += length+3
        noise = rng.gamma(.45, size=(b,15))
        noise *= rng.random((b,15)) < rng.uniform(.15,1,(b,1))
        noise[:,0] += 1e-8
        noise /= noise.sum(axis=1, keepdims=True)
        eps = 10**rng.uniform(-3.1,-.35,(b,1))
        test("perturbed tripartite cores", integerize((1-eps)*W+eps*noise))

for label, counts in stats.items():
    print(label, dict(counts))
print("Unresolved by both the exact cuts and the conservative moment test:", examples)
```
