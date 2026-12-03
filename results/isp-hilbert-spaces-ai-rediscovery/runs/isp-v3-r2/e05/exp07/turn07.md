```python
import mpmath as mp

# Test dense, nonperiodic profiles with log-activity range Theta(N).
# V[i,s] = sum_{A & i == 0} q_A z_s^A, so both sides of the
# Fourier-moment Gram matrix can be transformed by two-by-two additions.
def probe(k, profile, d=4):
    N = 1 << k
    mp.mp.dps = 2*N + 40
    r = [min(s, N-s) for s in range(N)]
    if profile == "ramp":
        g = [4*N-8*t for t in r]
    elif profile == "parity-ramp":
        g = [2*N+(-1)**s*(2*N-8*t) for s,t in enumerate(r)]
    else:
        g = [4*N if 4*t < N else 0 if 4*t > N else 2*N for t in r]
    a = [mp.mpf(2)**v/N for v in g]
    cs = [mp.cospi(mp.mpf(2*s)/N) for s in range(N)]
    moment = [sum(a[s]*cs[(s*t)%N] for s in range(N)) for t in range(N)]
    q = [mp.mpf(2)**(-sum((k-j)*(1<<j) for j in range(k) if A>>j&1))
         for A in range(N)]
    C = [[q[u]*q[v]*moment[(u-v)%N] for v in range(N)] for u in range(N)]
    def transform(c):
        for j in range(k):
            b = 1 << j
            for i in range(N):
                if not i&b:
                    c[i], c[i+b] = c[i]+c[i+b], c[i]
    for row in C:
        transform(row)
    C = [list(col) for col in zip(*C)]
    for row in C:
        transform(row)
    H = mp.eye(N) + mp.matrix(C)
    L = mp.cholesky(H)
    Y = mp.matrix(N,d)
    for i in range(N):
        for j in range(d):
            Y[i,j] = (int(i==j)-sum(L[i,t]*Y[t,j] for t in range(i)))/L[i,i]
    B = Y.T*Y
    ev = mp.eigsy(B,eigvals_only=True)
    return tuple(float(x) for x in (B[0,0],ev[0],ev[d-1]))

print("N profile: squared e-gap, minimum and maximum on first four coordinates")
for k in (3,4,5,6,7):
    for profile in ("ramp","parity-ramp","arc-step"):
        print(1<<k, profile, *("%.8f"%x for x in probe(k,profile)))
```
