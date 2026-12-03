```python
import mpmath as mp

# Extreme unequal activities: send the activity on S to infinity and set
# the others to zero. The resolvent then becomes the complementary projection.
# Compress it to the first four physical coordinates to look for tight probes.
def compression(k, S, d=4):
    N = 1 << k
    mp.mp.dps = 2*N + 40
    roots = [mp.expjpi(mp.mpf(2*s)/N) for s in range(N)]
    q = [mp.power(2, -(k-j)*(1 << j)) for j in range(k)]
    b = [[1+q[j]*roots[(s << j) % N] for j in range(k)] for s in S]
    G = mp.matrix([[mp.fprod(1+u.conjugate()*v for u,v in zip(row,col))
                    for col in b] for row in b])
    L = mp.cholesky(G)
    Y = mp.matrix(len(S), d)
    for r,row in enumerate(b):
        for i in range(d):
            entry = mp.fprod(row[j].conjugate() for j in range(k) if not (i >> j)&1)
            Y[r,i] = (entry-sum(L[r,t]*Y[t,i] for t in range(r)))/L[r,r]
    A = mp.eye(d) - Y.H*Y
    return [float(mp.re(A[0,0]))] + [float(x) for x in mp.eighe(A,eigvals_only=True)]

print("k cut  e-gap^2  spectrum of compressed complementary projection")
for k in range(3,7):
    N = 1 << k
    for name,S in [('arc',range(N//2)),('even',range(0,N,2)),
                   ('Thue-Morse',[s for s in range(N) if s.bit_count()%2==0])]:
        print(k,name,*['%.7f'%x for x in compression(k,S)])
```
