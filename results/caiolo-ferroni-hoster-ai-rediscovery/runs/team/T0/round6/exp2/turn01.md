```python
from itertools import product
from collections import Counter, defaultdict
from fractions import Fraction as Q
from scipy.optimize import linprog

sizes = (3, 3, 4, 4)
pieces = []
off = 0
for n in sizes:
    pieces.append(((1 << n) - 1) << off)
    off += n
E = (1 << off) - 1
def profile(F):
    return tuple(min(2, (F & p).bit_count()) for p in pieces)
def orbit(F):
    a,b,c,d = profile(F)
    return tuple(sorted((a,b)) + sorted((c,d)))
levels = [[] for _ in range(9)]
for parts in product(*[[0] + [1 << i for i in range(off) if p >> i & 1] + [p] for p in pieces]):
    F = sum(parts)
    levels[sum(profile(F))].append(F)
F4 = levels[4]
blocks = sum(levels[5:8], [])
print("parent flat counts", list(map(len, levels)), flush=True)

# end[m] counts chains of rank mask m ending at each possible last flat.
end = {}
for m in range(1,8):
    r = m.bit_length()
    prev = m ^ (1 << (r-1))
    end[m] = [(F, sum(v for J,v in end[prev] if J & F == J) if prev else 1)
              for F in levels[r]]
def lower(H):
    return (1,) + tuple(sum(v for J,v in end[m] if J & H == J) for m in range(1,8))
def gamma(f):
    def h(m):
        return sum((-1)**((m^k).bit_count()) * f[k] for k in range(16) if k & m == k)
    return (h(15), h(14)+h(13)+h(11), h(10))
def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))
def disc(g):
    a,b,c = g
    return b*b-4*a*c
def ratio(g):
    a,b,c = g
    return Q(b*b,4*a*c)
def quartic(g):
    a,b,c = g
    return (a,4*a+b,6*a+2*b+c,4*a+b,a)
lo4 = [lower(F) for F in F4]
base = gamma(lower(E) + tuple(map(sum,zip(*lo4))))
owned, delta = [], []
for H in blocks:
    ix = [i for i,F in enumerate(F4) if F & H == F]
    owned.append(sum(1 << i for i in ix))
    change = tuple(x-sum(lo4[i][k] for i in ix) for k,x in enumerate(lower(H)))
    delta.append(gamma((0,)*8 + change))
print("empty gamma",base,"quartic",quartic(base))
freps = sorted(set(map(orbit,F4)))
hreps = {}
for i,H in enumerate(blocks):
    sig = orbit(H)
    counts = tuple(sum(1 for j,F in enumerate(F4) if owned[i] >> j & 1 and orbit(F)==s)
                   for s in freps)
    rec = (H.bit_count(),lower(H)[2],counts,delta[i])
    assert hreps.setdefault(sig,rec)==rec
print("block orbit, size, rank-2 count, absorbed, delta")
for s,(n,l,cs,d) in sorted(hreps.items()):
    print(''.join(map(str,s)),n,l,sum(cs),d)

# Use bitsets to count every labeled third block, grouped by identical correction.
N = len(blocks)
right = [sum(1<<j for j in range(i+1,N) if not owned[i] & owned[j]) for i in range(N)]
groups = defaultdict(int)
for i,d in enumerate(delta):
    groups[d] |= 1<<i
def bits(x):
    while x:
        b=x & -x
        yield b.bit_length()-1
        x ^= b
hist = [Counter() for _ in range(4)]
examples = [{} for _ in hist]
def record(k,g,n,rep):
    hist[k][g] += n
    examples[k].setdefault(g,rep)
record(0,base,1,())
for i,d in enumerate(delta):
    g=plus(base,d)
    record(1,g,1,(i,))
    for j in bits(right[i]):
        g2=plus(g,delta[j])
        record(2,g2,1,(i,j))
        avail=right[i] & right[j]
        for e,mask in groups.items():
            t=avail & mask
            if t:
                record(3,plus(g2,e),t.bit_count(),(i,j,(t & -t).bit_length()-1))
print("scan: k, labeled count, distinct gamma, min D, min ratio, ratio minimizer, multiplicity, block masks (hex)")
for k,ctr in enumerate(hist):
    assert all(min(g)>0 for g in ctr)
    g=min(ctr,key=ratio)
    print(k,sum(ctr.values()),len(ctr),min(map(disc,ctr)),ratio(g),g,ctr[g],
          [hex(blocks[i]) for i in examples[k][g]])
gs=set().union(*hist)
worst=min(gs,key=disc)
print("overall distinct",len(gs),"negative D count",sum(sum(n for g,n in ctr.items() if disc(g)<0) for ctr in hist),
      "min D representative",worst,disc(worst),flush=True)

# Independent polynomial calculation: augmented flat recursion (Prop. 4.6),
# then remove the augmentation by Prop. 4.7. No flag h-numbers are used here.
def rebuild(sel):
    active = [F for j,F in enumerate(F4) if not any(owned[i] >> j & 1 for i in sel)]
    layers = levels[:4]+[active+[blocks[i] for i in sel],[E]]
    aug = {0:(1,)}
    for r in range(1,6):
        for H in layers[r]:
            v=[0]*(r+1)
            for s in range(r):
                step=r-s
                for F in layers[s]:
                    if F & H == F:
                        for j,z in enumerate(aug[F]):
                            for k in range(step+1):
                                v[j+k] -= (-1)**step*z
            aug[H]=tuple(v)
    out=[0]*6
    for s,layer in enumerate(layers):
        for F in layer:
            for j,z in enumerate(aug[F]):
                out[5-s+j] += (-1)**(5-s)*z
    assert out[-1]==0
    return tuple(out[:-1])
to_check = {(), next(examples[k][worst] for k in range(4) if worst in examples[k])}
for s in hreps:
    to_check.add((next(i for i,H in enumerate(blocks) if orbit(H)==s),))
for k,ctr in enumerate(hist):
    to_check.add(examples[k][min(ctr,key=ratio)])
for sel in to_check:
    g=base
    for i in sel: g=plus(g,delta[i])
    assert rebuild(sel)==quartic(g)
print("independent quartic reconstructions",len(to_check),flush=True)

# Rational dual bounds. Try one weight for all F, then one per rank
# profile up to arbitrary permutations, then one per true parent orbit.
fnum = [sum(orbit(F)==s for F in F4) for s in freps]
def cert(gval,delta_vals,mode):
    keys = [0 if mode==0 else tuple(sorted(f)) if mode==1 else f for f in freps]
    tags=sorted(set(keys))
    c=[sum(v for k,v in zip(keys,fnum) if k==u) for u in tags]
    rows = [tuple(sum(v for k,v in zip(keys,cs) if k==u) for u in tags)
            for n,l,cs,d in hreps.values()]
    if mode==0:
        w=[max([Q(0)]+[Q(v,row[0]) for row,v in zip(rows,delta_vals)])]
    else:
        sol=linprog(c,A_ub=[[-x for x in row] for row in rows],b_ub=[-v for v in delta_vals],
                    bounds=(0,None),method="highs")
        assert sol.success
        w=[Q(float(x)).limit_denominator(10**6) for x in sol.x]
    assert all(x>=0 for x in w)
    lhs=[sum(x*y for x,y in zip(row,w)) for row in rows]
    assert all(x>=v for x,v in zip(lhs,delta_vals))
    return gval+sum(x*y for x,y in zip(w,c)),list(zip(tags,w))
for s in map(Q,["-1/4","-1/2","-1","-2","-1/3","-2/3","-3/2"]):
    p,q=s.numerator,s.denominator
    def val(g): return q*q*g[0]+p*q*g[1]+p*p*g[2]
    dv=[val(rec[-1]) for rec in hreps.values()]
    unif=cert(val(base),dv,0)
    full=cert(val(base),dv,2)
    print("cut",str(s),"scaled baseline",val(base),"uniform bound",str(unif[0]),
          "uniform weight",str(unif[1][0][1]),"orbit LP bound",str(full[0]))
    if unif[0]>=0 and full[0]<0:
        mid=cert(val(base),dv,1)
        tight=mid if mid[0]<0 else full
        print("  cert",str(tight[0]),[(k,str(w)) for k,w in tight[1] if w])
for k in (0,2):
    b,w=cert(-base[k],[-rec[-1][k] for rec in hreps.values()],2)
    print("fractional lower bound for", "ABC"[k],str(-b))
```
