```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from math import prod

# Independent extraction using the split principal specialization of J_(s,s,s).
# Only the comparison calculation below uses the three-variable constant term.
def apply(f, factors):
    for n, m in factors.items():
        for _ in range(m):
            for j in range(len(f)-1, n-1, -1):
                f[j] -= f[j-n]
        for _ in range(-m):
            for j in range(n, len(f)):
                f[j] += f[j-n]
    return f

def cprime(beta):
    return Counter(beta[i]-j+1+2*sum(k >= j for k in beta[i+1:])
                   for i in range(3) for j in range(1,beta[i]+1))

def split(s):
    n = 3*s
    E = (5*s*s+9*s)//2
    J = E+3
    rho = (s,s,s)
    hook = cprime(rho)
    # C[i] = [u^i] J_rho[(1+u)/(1-t^2); t,t^2], as a t-series.
    C = [[0]*(J+1) for i in range(s+1)]
    for x in range(s+1):
        for y in range(min(x,s-x)+1):
            for w in range(min(y,s-x-y)+1):
                beta = (x,y,w)
                bar = (s-w,s-y,s-x)
                v = 2*(beta[1]+2*beta[2]+bar[1]+2*bar[2])
                ex = hook.copy()
                ex.subtract(cprime(beta))
                ex.subtract(cprime(bar))
                # Finite three-variable Macdonald norm / norm(1).
                for i in range(3):
                    for j in range(i+1,3):
                        h = 2*(j-i)
                        a = beta[i]-beta[j]
                        for b,sgn in ((h+2,1),(h-1,1),(h,-1),(h+1,-1)):
                            for r in range(b,b+a):
                                ex[r] += sgn
                if v <= J:
                    g = apply([1]+[0]*(J-v), ex)
                    f = C[x+y+w]
                    for i,c in enumerate(g,v):
                        f[i] += c
    assert C[0] == [int(i==6*s) for i in range(J+1)]
    # W_(n-i,i)(1,u) = u^i sum_j {n-2i choose j}_t u^j.
    # Undo this unitriangular matrix using only exact series arithmetic.
    for i in range(s):
        for j in range(i+1,s+1):
            k = j-i
            ex = Counter(range(n-2*i-k+1,n-2*i+1))
            ex.subtract(range(1,k+1))
            g = apply(C[i].copy(),ex)
            f = C[j]
            for r,c in enumerate(g):
                f[r] -= c
    # By (2.12)-(2.13) and Macdonald duality, multiply by b_mu/(1-t)^n.
    ex = Counter(range(1,s+1))
    ex.update(range(1,s+1))
    ex[1] -= n
    A = apply(C[s],ex)
    assert A[E+1:] == [0]*3
    return A[:E+1]

H = {(0,0,0,0):1}
for i,j in permutations(range(3),2):
    for k in (0,1):
        new = defaultdict(int,H)
        for key,c in H.items():
            w = list(key)
            w[i] += 1
            w[j] -= 1
            w[3] += k
            new[tuple(w)] -= c
        H = {key:c for key,c in new.items() if c}
orb = defaultdict(Counter)
for (e,f,d,k),c in H.items():
    orb[tuple(sorted((e,f,d)))][k] += c

def check_ct(s,A):
    # Evaluate the finite polynomial identity at a radix large enough to
    # separate *signed* coefficients. Bound both sides, not only the CT.
    G1 = prod(i*(i+2)*(i+4) for i in range(2,s+1))
    ct_bound = (1<<12)*(s+1)*(1<<(4*s))*G1
    bound = ct_bound + 6*max(map(abs,A))
    bits = 8*((bound.bit_length()+8)//8)
    width = bits//8
    B = 1<<bits
    def gb(n,r):
        return g(n,min(r,n-r)) if 0<=r<=n else 0
    @cache
    def g(n,r):
        return 1 if not r else gb(n-1,r-1)+(gb(n-1,r) << (bits*r))
    S = 0
    for (e,f,d),h in orb.items():
        T = sum(gb(s,v+d)*gb(s,v)*gb(2*s-2*v-d,s+e-v)
                for v in range(min(s-d,s+e,s+f)+1))
        S += sum((c*T) << (bits*i) for i,c in h.items() if c)
    g.cache_clear()
    for i in range(2,s+1):
        for n in (i,i+2,i+4):
            S *= ((1 << (bits*n))-1)//(B-1)
    assert all(c>=0 for c in A) or print("signed vector",s,[(i,c) for i,c in enumerate(A) if c<0])
    def pack(a):
        return int.from_bytes(b''.join(c.to_bytes(width,'little') for c in a),'little')
    value = pack([max(0,c) for c in A])-pack([max(0,-c) for c in A])
    assert S == 6*value
    return bits

for s in (1,2,5,8,12,16,20,24):
    A = split(s)
    bits = check_ct(s,A)
    nz = [i for i,c in enumerate(A) if c]
    print("s",s,"independent full identity OK; support", (nz[0],nz[-1]),
          "lowest four",A[nz[0]:nz[0]+4],"first unprotected",A[-s-2],
          "holes",nz[-1]-nz[0]+1-len(nz),"negatives",sum(c<0 for c in A),
          "radix bits",bits,flush=True)
```
