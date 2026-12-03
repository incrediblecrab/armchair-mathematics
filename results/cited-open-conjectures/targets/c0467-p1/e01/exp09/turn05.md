```python
from itertools import permutations
from collections import Counter
from math import factorial, prod
import sympy as sp

G = [tuple((-1 if m >> i & 1 else 1)*p[i] for i in range(4))
     for p in permutations(range(1,5)) for m in range(16)]
def mul(g,h):
    return tuple((1 if j>0 else -1)*g[abs(j)-1] for j in h)
def typ(g):
    p,n,seen = [],[],set()
    for i in range(4):
        if i in seen: continue
        j,sg,l = i,1,0
        while j not in seen:
            seen.add(j)
            sg *= 1 if g[j]>0 else -1
            j = abs(g[j])-1
            l += 1
        (p if sg==1 else n).append(l)
    return tuple(sorted(p)),tuple(sorted(n))
ts = list(dict.fromkeys(map(typ,G)))
size = Counter(map(typ,G))
def marks(gens):
    H,seen = [G[0]],{G[0]}
    for x in H:
        for i in gens:
            y = mul(x,G[i])
            if y not in seen:
                seen.add(y)
                H.append(y)
    cnt = Counter(map(typ,H))
    assert all(384*cnt[t]%(size[t]*len(H))==0 for t in ts)
    return [384*cnt[t]//(size[t]*len(H)) for t in ts]

cyc = [next(i for i,g in enumerate(G) if typ(g)==t) for t in ts]
A = sp.Matrix([marks([i]) for i in cyc]).T
diag = [int(A[i,i]) for i in range(20)]
N = sp.diag(*diag)*A.inv()
assert all(x.is_Integer for x in N)
N = [[int(x) for x in row] for row in N.tolist()]
def apply(v):
    return [sum(x*y for x,y in zip(row,v)) for row in N]
def cert(v):
    u = apply(v)
    assert all(x>=0 and x%m==0 for x,m in zip(u,diag))
    z = [x//m for x,m in zip(u,diag)]
    assert list(A*sp.Matrix(z))==v
    return z

r = [len(p) for p,n in ts]
c = [2**(len(p)+len(n))*prod(p) for p,n in ts]
d = [1+int(any(j%2 for j in p)) for p,n in ts]
def vol(s,a):
    return [factorial(s*j)*(C**s//D)*a**(s*j) for j,C,D in zip(r,c,d)]
def diffs(rows):
    while rows:
        yield rows[0]
        rows = [[b-a for a,b in zip(u,v)] for u,v in zip(rows,rows[1:])]

# Noncyclic terms for V(1), Delta V(1), ...; check cyclic residuals exactly.
exc = {
(1,0): [(2,(1,48,16)),(1,(16,96,256)),(1,(1,2,16,96)),(1,(1,2,16,108)),
        (1,(112,256,48,16)),(1,(15,112,256,48,16)),(1,(1,2,4,8,48,16)),
        (1,(1,2,4,8,16,96,256)),(1,(1,2,4,8,112,256,48,16))],
(1,1): [(6,(1,16)),(5,(16,96)),(7,(48,16)),(1,(1,2,100)),(1,(1,48,16)),
        (2,(3,16,96)),(1,(3,17,97)),(1,(7,128,32)),(4,(1,2,16,96))],
(1,2): [(1,(3,112)),(2,(48,16)),(4,(48,17)),(2,(112,256))],
(2,0): [(1,(15,117,262,48))]}
for s in (1,2):
    nums = []
    for k,v in enumerate(diffs([vol(s,a) for a in range(1,4*s+2)])):
        t = v[:]
        extra = exc.get((s,k),[])
        for m,h in extra:
            t = [x-m*y for x,y in zip(t,marks(h))]
        nums.append(sum(cert(t))+sum(m for m,h in extra))
    print("s",s,"number of orbits in each Newton coefficient:",nums,flush=True)

# The ratios V_j/V_i for negative entries N_ij decrease weakly in s and a.
v = vol(3,1)
slack = []
for i,row in enumerate(N):
    assert row[i]==1 and 384%diag[i]==0
    assert all(r[j]<=r[i] and c[j]<=c[i] for j,k in enumerate(row) if k<0)
    slack.append(v[i]+sum(k*v[j] for j,k in enumerate(row) if k<0))
assert min(slack)>0
assert all(C%D==0 for C,D in zip(c,d))
for s in range(3,10):
    for a in range(384):
        assert all(x%m==0 for x,m in zip(apply(vol(s,a)),diag))
assert factorial(8)%384==0
assert all(pow(C,8,384)==pow(C,10,384) and D==1
           for j,C,D in zip(r,c,d) if j==0)
print("s>=3: minimum dominance slack",min(slack),
      "; residue pairs verified",7*384,"; s>=8 has period two mod 384",flush=True)

# Check odd-a effectiveness for whole dilation progressions, not only samples.
stab = {
():[1],(1,):[1],(1,1):[1,1],(2,):[1,-1],
(1,1,1):[1,2,1],(1,2):[1,0,-1],(3,):[1,-1,1],
(1,1,1,1):[1,3,2,3,1],(1,1,2):[1,1,0,-1,-1],
(1,3):[1,0,-1,0,1],(2,2):[1,-1,2,-1,1],(4,):[1,-1,0,1,-1]}
irr = []
for m in range(5):
    for i in range(len(stab[(1,)*m])):
        for j in range(len(stab[(1,)*(4-m)])):
            row = []
            for p,n in ts:
                ls=p+n
                z=0
                for mask in range(1<<len(ls)):
                    left = tuple(sorted(x for k,x in enumerate(ls) if mask>>k&1))
                    if sum(left)!=m: continue
                    right = tuple(sorted(x for k,x in enumerate(ls) if not(mask>>k&1)))
                    sg = (-1)**sum(not(mask>>k&1) for k in range(len(p),len(ls)))
                    z += sg*stab[left][i]*stab[right][j]
                row.append(z)
            irr.append(row)
assert all(sum(x*y*size[t] for x,y,t in zip(u,v,ts))==384*(i==j)
           for i,u in enumerate(irr) for j,v in enumerate(irr))
weighted = [[x*size[t] for x,t in zip(row,ts)] for row in irr]
for s in range(1,13):
    dim = 4*s
    den = []
    for p,n in ts:
        f = [1,-1]
        for l,sg in [(l,1) for l in p]*s+[(l,-1) for l in n]*s:
            f = [x-sg*y for x,y in zip(f+[0]*l,[0]*l+f)]
        den.append(f)
    vals = []
    for b in range(dim+1):
        a = 1+2*b
        rows = []
        for (p,n),f in zip(ts,den):
            R=s*len(p)
            O=s*sum(l%2 for l in p)
            if O%2:
                assert s*(sum(l%2==0 for l in p)+sum(l%2 for l in n))>=R-O+1
            fixed=[((2*a*k+1)**R+(-1)**(k*O)*(2*a*k+1)**(R-O))//2
                   for k in range(dim+1)]
            rows.append([sum(f[j]*fixed[k-j] for j in range(k+1))
                         for k in range(dim+1)])
        assert list(map(sum,rows))==vol(s,a)
        flat = [sum(x*y for x,y in zip(w,col)) for col in zip(*rows) for w in weighted]
        assert all(x%384==0 for x in flat)
        vals.append([x//384 for x in flat])
    bad = [(k,min(vec)) for k,vec in enumerate(diffs(vals)) if min(vec)<0]
    print("odd-a irreducible multiplicities: s",s,"degrees 0..",dim,
          "negative Newton minima",bad,flush=True)
```
