```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict, deque
from functools import lru_cache, reduce
from operator import xor
from math import comb, prod

# An explicit placement to check independently of the exhaustive heavy screen.
E = [tuple(int(i == j) for j in range(5)) for i in range(5)]
Z = (0,)*5
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def mul(k,a): return tuple(k*x for x in a)
u = add(E[3], E[4])
v = add(E[0], mul(-1,E[1]))
H = [Z]+E+[add(u,mul(-1,e)) for e in E[:3]]+[u]
G = H+[mul(8,v),add(u,mul(8,v))]
m = [38,47]+[63]*7+[47,31,31]
def projection(a): return ((a[0]+a[1])%64,(a[2]+a[3])%64,a[4]%64)
assert len(set(tuple(x%64 for x in a) for a in G)) == 12
assert sorted(Counter(map(projection,G)).values()) == [2]*6
assert sum(m)==635 and sum(x>=48 for x in m)==7 and sum(x>=32 for x in m)==10
print("explicit labels",G,"multiplicities",m,flush=True)
for scale in (16,8):
    q = 64//scale
    c = [x//scale for x in m]
    c[0] += c[10]; c[9] += c[11]
    pairs = [(1,6),(2,7),(3,8),(4,5)]
    # In each of the four pairs the counts agree modulo q, hence agree
    # as integers since each individual capacity there is less than q.
    assert all(max(c[i],c[j])<q for i,j in pairs)
    N = Counter()
    for a in product(*(range(1+min(c[i],c[j])) for i,j in pairs)):
        s=sum(a)
        w=prod(comb(c[i],t)*comb(c[j],t) for (i,j),t in zip(pairs,a))
        for b in range(c[9]+1):
            if (s+b)%q: continue
            for z in range(c[0]+1):
                N[2*s+b+z] += w*comb(c[9],b)*comb(c[0],z)
    print("scale",scale,"aggregate caps",c[:10],"indexed packet counts",N[q],N[5*q],flush=True)
witness = [0]+[32]*8+[40,0,24]
ws = tuple(sum(k*g[j] for k,g in zip(witness,G)) for j in range(5))
assert sum(witness)==320 and all(a<=b for a,b in zip(witness,m)) and not any(x%64 for x in ws)
print("original 320 witness",witness,"integer sum",ws,flush=True)

# Classify ALL distinct ten-heavy rank-five parities, without assuming
# anything about the fiber quotient. A repeated parity already gives 2+2.
B=(0,1,2,4,8,16)
outside=sorted(set(range(32))-set(B))
todo=set(combinations(outside,4))
gens=[[x^(1 if (x>>1).bit_count()%2==0 else 0) for x in range(32)]]
for i in range(1,5):
    gens.append([x^((1|(1<<i)) if ((x^(x>>i))&1) else 0) for x in range(32)])
def neighbors(t):
    for g in gens: yield tuple(sorted(g[x] for x in t))
    for p in t:
        if p&1:
            yield tuple(sorted(x^(p^1) if x!=p and x&1 else x for x in t))
orbits=[]
while todo:
    root=min(todo); todo.remove(root); queue=deque([root]); n=1
    while queue:
        for t in neighbors(queue.popleft()):
            if t in todo:
                todo.remove(t); queue.append(t); n+=1
    orbits.append((root,n))
assert sum(n for _,n in orbits)==comb(26,4)
print("unmarked parity orbits",len(orbits),flush=True)

def subsetxor(p):
    t=[0]
    for x in p: t += [a^x for a in t]
    return t

def code_data(t):
    p=B+t
    xx=subsetxor(p)
    code=[i for i in range(1024) if not (i.bit_count()&1 or xx[i])]
    code.sort(key=lambda i:i>>6)
    assert [i>>6 for i in code]==list(range(16))
    cols=[sum(((code[1<<j]>>i)&1)<<j for j in range(4)) for i in range(10)]
    return p,xx,code,cols

def markings(cols):
    # The last four columns form the standard basis of the dependency
    # code. Its column multiset stabilizer induces every point automorphism,
    # together with arbitrary permutations of equal columns.
    C=Counter(cols); gl=[]
    for im in permutations(sorted(set(cols)-{0}),4):
        T=subsetxor(im)
        if len(set(T))==16 and Counter(T[x] for x in cols)==C: gl.append(T)
    marks=defaultdict(list)
    for m3 in combinations(range(10),3):
        key=min(tuple(sorted(T[cols[i]] for i in m3)) for T in gl)
        marks[key].append(m3)
    return [(v[0],len(v)) for v in marks.values()]

ALL=(1<<32)-1
LO=(0x55555555,0x33333333,0x0f0f0f0f,0x00ff00ff,0x0000ffff)
@lru_cache(maxsize=120000)
def shifted(mask,r):
    for i,lo in enumerate(LO):
        if r&(1<<i):
            s=1<<i
            mask=((mask&lo)<<s)|((mask&(ALL^lo))>>s)
    return mask

def heavy_count(A):
    if not A[0]&1 or min(A)==0: return 0
    span=[0]; steps=[]
    while len(span)<16:
        h=min((i for i in range(1,16) if i not in span),
              key=lambda i:prod(A[i^j].bit_count() for j in span))
        steps.append(tuple(A[h^j] for j in span))
        span += [h^j for j in span]
    def visit(k,vals):
        allowed=ALL
        for a,b in zip(steps[k],vals):
            allowed &= shifted(a,b)
            if not allowed: return 0
        if k==3: return allowed.bit_count()
        total=0
        while allowed:
            z=allowed&-allowed; allowed-=z; b=z.bit_length()-1
            total+=visit(k+1,vals+[b^x for x in vals])
        return total
    return visit(0,[0])

grand=Counter()
for t,orb in orbits:
    p,xx,code,cols=code_data(t)
    carry=[sum(((sum((p[i]>>k)&1 for i in range(10) if d>>i&1)//2)&1)<<k
               for k in range(5)) for d in code]
    @lru_cache(None)
    def pair_sums(eligible,r):
        ids=[i for i in range(10) if eligible>>i&1]
        if not 0<=r<=len(ids): return 0
        out=0
        for ii in combinations(ids,r): out |= 1<<xx[sum(1<<j for j in ii)]
        return out
    stats=Counter(); survivors=[]
    for m3,mult in markings(cols):
        med=sum(1<<i for i in m3); A=[]
        for d,c in zip(code,carry):
            f=0; w=d.bit_count()
            for L in (4,20):
                f |= pair_sums(1023^(d&med),(L-w)//2)
            A.append(ALL^shifted(f,c))
        n=heavy_count(A)
        stats["marks"]+=1; stats["marked triples"]+=mult
        stats["surviving marks"]+=int(n>0); stats["heavy lifts"]+=n
        stats["heavy lifts over all 120 marks"]+=mult*n
        if n: survivors.append((m3,mult,n))
    assert stats["marked triples"]==120
    grand.update(stats)
    if survivors:
        print("extra parities",t,"basis presentations",orb,"marks",stats["marks"],
              "surviving (medium indices,mark orbit size,heavy lifts)",survivors,flush=True)
print("TOTAL",dict(grand),flush=True)
```
