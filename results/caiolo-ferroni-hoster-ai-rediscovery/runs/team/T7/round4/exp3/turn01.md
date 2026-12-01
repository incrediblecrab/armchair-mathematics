```python
from math import comb, factorial, prod
import sympy as sp

# Work in one ambient graph K_{3,10} + triangle. For each cyclic C,
# [E\C,E] is the flat lattice of the cographic matroid of C itself.
mmax = 10
profiles = [(e,a,b,c,mmax-e-a-b-c)
            for e in range(mmax+1) for a in range(mmax-e+1)
            for b in range(mmax-e-a+1) for c in range(mmax-e-a-b+1)]
idx = {p:i for i,p in enumerate(profiles)}
N = 8*len(profiles)
rmax = 21
levels = [[] for _ in range(rmax+1)]
weight = []
for i,p in enumerate(profiles):
    e,a,b,c,q = p
    weight.append(factorial(mmax)//prod(factorial(z) for z in p))
    for h in range(8):
        ab,ac,bc = (h>>0)&1,(h>>1)&1,(h>>2)&1
        deg = (a+b+q+ab+ac, a+c+q+ab+bc, b+c+q+ac+bc)
        if 1 in deg:
            continue
        u = sum(z>0 for z in deg)
        # Any two nontrivial cyclic components would require four hubs.
        nullity = a+b+c+2*q+h.bit_count()-u+int(u>0)
        levels[nullity].append(8*i+h)

# Symmetric-power superset transform, acting on orbit TOTALS. First
# upgrade existing pairs; only afterwards distribute the empty masks.
moves = []
for s,t in [(1,4),(2,4),(3,4),(0,1),(0,2),(0,3),(0,4)]:
    group = []
    for i in sorted(range(len(profiles)), key=lambda i:profiles[i][s]):
        p = profiles[i]
        for k in range(1,p[s]+1):
            v = list(p)
            v[s] -= k
            v[t] += k
            group.append((8*i,8*idx[tuple(v)],comb(p[s],k)))
    moves.append(group)

def supersets(v):
    for group in moves:
        for i,j,w in group:
            for h in range(8):
                v[j+h] += w*v[i+h]
    for bit in (1,2,4):
        for i in range(N):
            if not i&bit:
                v[i|bit] += v[i]

# K=(F*)^{-1}, Z_{s,t}=(-x)^rank(s,t); Props. 4.6-4.7 give K H*=Z.
# Evaluate at a radix larger than every final coefficient: by Thm. 4.9
# each maximal chain contributes at most 2^(r-1) at x=1, and its EL
# labels determine it, so there are at most 33^r maximal chains.
B = 1 << 160
assert (2*33)**rmax < B
kernel = [(-1)**k * ((B**(k+1)-1)//(B-1)) for k in range(rmax+1)]
res = [0]*N
for k,ids in enumerate(levels):
    for i in ids:
        res[i] = weight[i//8]*(-B)**k
for j in range(rmax):
    v = [0]*N
    for i in levels[j]:
        v[i] = res[i]
    supersets(v)
    for k in range(j+1,rmax+1):
        f = kernel[k-j]
        for i in levels[k]:
            res[i] -= f*v[i]

# Independent constant-term check: the cographic characteristic
# polynomial at zero is the signed subset sum over graphic forests.
def constant_from_forests(m,h):
    states = {(1,2,4):1}
    choices = [[(0,0),(s,1)] for bit,s in enumerate((3,5,6)) if h>>bit&1]
    choices += [[(s,s.bit_count()) for s in range(8)]]*m
    for options in choices:
        new = {}
        for partition,w in states.items():
            for s,k in options:
                hit = [b for b in partition if b&s]
                if len(hit) != s.bit_count():
                    continue
                other = [b for b in partition if not b&s]
                key = tuple(sorted(other + ([sum(hit)] if hit else [])))
                new[key] = new.get(key,0) + (-1)**k*w
        states = new
    return (-1)**(m+2)*sum(states.values())

t = sp.Symbol('t')
def variations(signs):
    s = [a for a in signs if a]
    return sum(a!=b for a,b in zip(s,s[1:]))

def sturm(P):
    S = P.sqf_part()
    chain = [S,S.diff()]
    while chain[-1].degree()>0:
        A,D = chain[-2:]
        # Positive-leading divisor makes pseudo-remainder a POSITIVE
        # multiple of the ordinary remainder, preserving the Sturm signs.
        R = -A.prem(D if D.LC()>0 else -D)
        assert not R.is_zero
        chain.append(R.primitive()[1])
    vm = variations([sp.sign(Q.LC())*(-1)**Q.degree() for Q in chain])
    vz = variations([sp.sign(Q.eval(0)) for Q in chain])
    return int(S.degree()), vm, vz

prev = {}
for m in range(4,11):
    for h in (0,1,3,7):
        r = 2*m-2+h.bit_count()
        n = r-1
        i = idx[mmax-m,0,0,0,m]
        z,rem = divmod(res[8*i+h],weight[i])
        assert rem==0 and z>0
        H = []
        for _ in range(r):
            z,a = divmod(z,B)
            H.append(a)
        assert z==0 and H==H[::-1] and H[0]==constant_from_forests(m,h)
        rem = H.copy()
        gamma = []
        for k in range(n//2+1):
            a = rem[k]
            gamma.append(a)
            for l in range(n-2*k+1):
                rem[k+l] -= a*comb(n-2*k,l)
        assert not any(rem) and min(gamma)>=0
        P = sp.Poly.from_list(gamma[::-1],gens=t,domain=sp.ZZ)
        sd,vm,vz = sturm(P)
        order = "-"
        if h in prev and vm-vz==sd:
            # Joint rational isolation; tags are printed from -infinity
            # to zero: o = previous m, n = current m, = = shared root.
            I = sp.polys.polytools.intervals(
                [prev[h].as_expr(),P.as_expr()],strict=True)
            order = ''.join('=' if len(tags)==2 else ('o' if 0 in tags else 'n')
                            for _,tags in I)
        prev[h] = P
        print(f"m={m} |T|={h.bit_count()} Hlow={H[:n//2+1]} "
              f"degG,sqf,V-,V0={(P.degree(),sd,vm,vz)} order={order}",
              flush=True)
        if vm-vz!=sd or (m,h) in ((4,0),(10,7)):
            print("  gamma ascending:",gamma,flush=True)
```
