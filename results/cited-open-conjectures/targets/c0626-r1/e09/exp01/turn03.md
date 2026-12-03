```python
from itertools import combinations, product, permutations
from collections import Counter
from functools import reduce
from operator import xor

# Can the 17 terms left by a five-pair remainder really avoid both 6 and 12?
# For fixed singleton lifts and intact pair sums their total T is known.
# Avoidance is equivalent to missing 0 at length 6 and T at length 5.
P = range(9)
A = [[3*((i//3+j//3)%3)+(i%3+j%3)%3 for j in P] for i in P]
N = [3*((-(i//3))%3)+(-(i%3))%3 for i in P]
def plus(g,h):
    return 9*((g//9)^(h//9))+A[g%9][h%9]
def minus(g):
    return 9*(g//9)+N[g%9]
def sub(g,h):
    return plus(g,minus(h))

U = range(1,8)
quads = [q for q in combinations(U,4) if reduce(xor,q)==0]
# Invert the seven quadruple sums by a lookup on each F_3 coordinate.
def qmap(s):
    return tuple(sum(s[j-1] for j in q)%3 for q in quads)
inv = {qmap(s):s for s in product(range(3),repeat=7)}
assert len(inv)==3**7
group = []
for a,b,c in permutations(U,3):
    if a^b == c: continue
    group.append(tuple(((a if i&1 else 0)^(b if i&2 else 0)^(c if i&4 else 0))-1 for i in U))
assert len(group)==168

FULL=(1<<72)-1
def mask_for(f):
    return sum(1<<g for g in range(72) if f(g))
lo=[mask_for(lambda g,b=b: not ((g//9)>>b)&1) for b in range(3)]
cx=[mask_for(lambda g,i=i: g%3==i) for i in range(3)]
cy=[mask_for(lambda g,i=i: (g%9)//3==i) for i in range(3)]
def shift(v,g):
    if not v: return 0
    z,s=divmod(g,9)
    y,x=divmod(s,3)
    if x==1: v=((v&(FULL^cx[2]))<<1)|((v&cx[2])>>2)
    if x==2: v=((v&(FULL^cx[0]))>>1)|((v&cx[0])<<2)
    if y==1: v=((v&(FULL^cy[2]))<<3)|((v&cy[2])>>6)
    if y==2: v=((v&(FULL^cy[0]))>>3)|((v&cy[0])<<6)
    for b in range(3):
        if z>>b&1:
            t=9<<b
            v=((v&lo[b])<<t)|((v&(FULL^lo[b]))>>t)
    return v
assert all(shift(1<<i,j)==1<<plus(i,j) for i in range(72) for j in range(72))

def push(d,g):
    return [1]+[d[k]|shift(d[k-1],g) for k in range(1,6)]
def candidates(s):
    return [(9*z+x,9*z+y) for z in range(8) for x in P
            if (y:=A[s][N[x]])>=x]
def solve(single,sites):
    gs=tuple(9*i+single[i-1] for i in U)
    T=reduce(plus,gs+tuple(sites),0)
    d=[1,0,0,0,0,0]
    for g in gs: d=push(d,g)
    if d[5]>>T&1: return None
    # q is the contribution of the newly selected one or two endpoints.
    def forbidden(d,q,j):
        return ((d[6-j]>>minus(q))|(d[5-j]>>sub(T,q)))&1
    opts={}
    for s in set(sites):
        if forbidden(d,s,2): return None
        opts[s]=[(x,y) for x,y in candidates(s)
                 if not forbidden(d,x,1) and not forbidden(d,y,1)]
        if not opts[s]: return None
    order=sorted(sites,key=lambda s:(len(opts[s]),s))
    def visit(d,i,start):
        s=order[i]
        if forbidden(d,s,2): return None
        for j in range(start,len(opts[s])):
            x,y=opts[s][j]
            if forbidden(d,x,1) or forbidden(d,y,1): continue
            if i==4: return ((x,y),)
            below=visit(push(push(d,x),y),i+1,j if order[i+1]==s else 0)
            if below is not None: return ((x,y),)+below
        return None
    return visit(d,0,0)

for text,H in [('210110000',(1,3)),('220100000',(3,4,5))]:
    sites=[i for i in P for _ in range(int(text[i]))]
    seen=set(); census=Counter(); example=None
    for qs in product(H,repeat=7):
        a=inv[tuple(v//3 for v in qs)]; b=inv[tuple(v%3 for v in qs)]
        s=tuple(3*x+y for x,y in zip(a,b))
        if s in seen: continue
        orb={tuple(s[i] for i in perm) for perm in group}
        seen.update(orb)
        w=solve(s,sites)
        census[w is not None,'orbits']+=1
        census[w is not None,'assignments']+=len(orb)
        if w is not None and example is None:
            gs=tuple(9*i+s[i-1] for i in U)+tuple(v for pair in w for v in pair)
            counts={k:sum(reduce(plus,t,0)==0 for t in combinations(gs,k)) for k in (6,12)}
            assert counts=={6:0,12:0}
            example=(s,w,counts)
    print(text,'17-term avoiding kernel exists?',dict(census),
          'first kernel (singleton sites, encoded endpoint pairs, indexed counts)',example,flush=True)
```
