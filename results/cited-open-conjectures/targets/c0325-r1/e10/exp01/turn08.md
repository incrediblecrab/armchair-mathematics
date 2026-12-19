```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd
from pysat.solvers import Solver
from pysat.formula import IDPool

# Exact joint sweep for a fixed owner assignment. The initial column order,
# orders within columns, and entire slope order are SAT variables.
def joint_sweep(points, lines, infinity, p):
    lines={frozenset(L) for L in lines}
    assert all(sum({i,j}<=L for L in lines)==1 for i,j in combinations(points,2))
    inf=frozenset(infinity)
    assert inf in lines and p in inf
    finite=sorted(set(points)-inf)
    cols=[]; ev=defaultdict(list)
    for L in sorted(lines-{inf},key=lambda x:tuple(sorted(x))):
        I=L&inf
        assert len(I)<=1
        block=sorted(L-inf)
        if p in I:
            cols.append(block)
        elif len(block)>=2:
            ev[("marked",min(I)) if I else ("free",tuple(block))].append(block)
    n=len(finite)
    assert sorted(x for col in cols for x in col)==finite
    group={x:g for g,col in enumerate(cols) for x in col}
    blocks=list(ev.values())
    epoch={}
    for e,bs in enumerate(blocks):
        assert len(set(x for b in bs for x in b))==sum(map(len,bs))
        for b in bs:
            for i,j in combinations(b,2):
                assert (i,j) not in epoch and group[i]!=group[j]
                epoch[i,j]=e
    assert len(epoch)+sum(len(b)*(len(b)-1)//2 for b in cols)==n*(n-1)//2
    pool=IDPool(); cnf=[]
    def before(tag,i,j):
        assert i!=j
        if i>j:return -before(tag,j,i)
        return pool.id((tag,i,j))
    def total(tag,items):
        for i,j,k in combinations(sorted(items),3):
            a,b,c=before(tag,i,j),before(tag,j,k),before(tag,i,k)
            cnf.extend(([-a,-b,c],[a,b,-c]))
    total("event",range(len(blocks)));total("column",range(len(cols)))
    for col in cols:total("y",col)
    def sign(e,i,j):
        if i>j:return -sign(e,j,i)
        if group[i]==group[j]:return before("y",i,j)
        f=epoch[i,j]
        assert f!=e
        key=("sign",e,i,j)
        if key in pool.obj2id:return pool.id(key)
        z=pool.id(key); a=before("column",group[i],group[j]); b=before("event",f,e)
        # z == (a XOR b): order at -infinity, toggled iff pair has crossed.
        cnf.extend(([a,b,-z],[-a,-b,-z],[-a,b,z],[a,-b,z]))
        return z
    for e,bs in enumerate(blocks):
        for L in bs:
            for k in set(finite)-set(L):
                a=sign(e,L[0],k)
                for i in L[1:]:
                    b=sign(e,i,k)
                    cnf.extend(([-a,b],[a,-b]))
    with Solver(name="cadical195",bootstrap_with=cnf) as so:
        res=so.solve()
        if not res:return res,len(blocks),pool.top,len(cnf)
        pos=set(x for x in so.get_model() if x>0)
    def yes(l):return (abs(l) in pos)==(l>0)
    def order(tag,xs):
        return sorted(xs,key=lambda j:sum(yes(before(tag,i,j)) for i in xs if i!=j))
    gs=order("column",range(len(cols)))
    initial=[x for g in gs for x in order("y",cols[g])]
    perm=initial.copy()
    for e in order("event",range(len(blocks))):
        for L in blocks[e]:
            q=sorted(perm.index(x) for x in L)
            assert q==list(range(q[0],q[-1]+1))
            perm[q[0]:q[-1]+1]=perm[q[0]:q[-1]+1][::-1]
    assert perm==[x for g in reversed(gs) for x in order("y",cols[g])]
    return res,len(blocks),pool.top,len(cnf)

def real_lines(V):
    lines=set()
    for i,j in combinations(range(len(V)),2):
        a,b,c=V[i];x,y,z=V[j]
        l,m,n=b*z-c*y,c*x-a*z,a*y-b*x
        lines.add(frozenset(k for k,(x,y,z) in enumerate(V) if l*x+m*y+n*z==0))
    return lines

finite=[(0,0),(1,0),(3,0),(0,1),(2,1),(1,2)]
def direction(x,y):
    i=x[0]-y[0];j=x[1]-y[1];d=gcd(i,j)
    if i<0 or (not i and j<0):d=-d
    return (i//d,j//d,0)
dirs=sorted({direction(x,y) for x,y in combinations(finite,2)}-{(1,0,0)})
V=[(1,0,0)]+dirs+[(x,y,1) for x,y in finite]
control=joint_sweep(list(range(len(V))),real_lines(V),range(1+len(dirs)),0)
assert control[0]
print("independently replayed a SAT sweep of the real (1,6,6) control:",control,flush=True)

def owner_lines(p,q,red,blue):
    a=sum(p);b=sum(q);P=a+b
    lines=set()
    for offset,part in ((0,p),(a,q)):
        for h in part:
            lines.add(frozenset([P]+list(range(offset,offset+h))))
            offset+=h
    for i,j,k in red:lines.add(frozenset((i,j,a+k)))
    for K,i in blue:lines.add(frozenset([i]+[a+k for k in K]))
    for i in range(a):
        for j in range(a,a+b):
            if not any({i,j}<=L for L in lines):lines.add(frozenset((i,j)))
    points=list(range(P+1))
    assert all(sum({i,j}<=L for L in lines)==1 for i,j in combinations(points,2))
    assert all(not ({P}&L and any(x<a for x in L) and any(a<=x<P for x in L)) for L in lines)
    assert all(1 in (len(L&{P}),sum(x<a for x in L),sum(a<=x<P for x in L)) for L in lines)
    return points,lines,frozenset([P]+list(range(p[0]))),P

models=[
((4,3,2,1,1),[1,7,9,5,4,10,5,2,8,3,0,6],
 [((0,5),2),((0,6),0),((0,8),7),((1,4),4),((1,9),7),((2,7),1),((3,4),1),((3,10),5),
  ((1,5,7),5),((2,4,8),5),((2,5,10),4),((2,6,9),2),((3,6,7),6),
  ((1,6,8,10),1),((3,5,8,9),0),((0,4,7,9,10),3)]),
((4,3,1,1,1,1),[7,2,8,9,10,0,5,1,4,6,6,3],
 [((0,5),1),((0,6),7),((0,10),4),((1,4),1),((2,4),5),((2,7),3),((3,4),3),((3,9),4),((4,10),0),
  ((1,5,7),5),((1,6,9),0),((1,8,10),3),((2,6,8),4),((3,5,8),0),
  ((2,5,9,10),6),((3,6,7,10),1),((0,4,7,8,9),2)])]
for j,(q,owners,blue) in zip((791,874),models):
    red=[(i,k,r) for (i,k),r in zip(product(range(6),(6,7)),owners)]
    print("one fixed joint cover, (1,8,11), IDs 0,",j,
          "sweep feasible/events/variables/clauses:",
          joint_sweep(*owner_lines((6,2),q,red,blue)),flush=True)

# Exact joint geometric sweep, now quantifying over owners, for nine (9,10)
# profiles. Seven red points and p are on the line sent to infinity. The
# two finite red points must each spend seven distinct blue points, one per
# marked red direction; this leaves only three, so each owns at most one
# other blue secant. If blue occupies two verticals x=0,1, each remaining
# nonvertical direction therefore consumes one of at most two such owners.
#
# For u and v blue ordinates on the two verticals there are >= u+v-1=9
# different slopes: traverse any monotone path in the u-by-v difference
# table (decreasing first ordinate, increasing second). There are at most
# 7+2=9. Equality forces all adjacent ordinate gaps in both columns equal:
# swap the two steps around any elementary square in such a full path.
# Both increasing paths must give the same entire sorted set of 9 slopes.
# Thus shear, translate and scale to ordinates 0..u-1 and 0..v-1.
# Nonmarked slopes must be single-cell extrema (two distinct owners total).
def profile_pass(a,b,p,o,q,v):
    # Re-evaluate the exact unweighted screens and the complete BMY witness
    # palette from the exhaustive minimization, without relying on row IDs.
    from math import comb
    M=Counter()
    for j in p:M[1,j,0]+=1
    for j in o:M[0,j,1]+=1
    for j in q:M[1,0,j]+=1
    for j in v:M[0,1,j]+=1
    M[0,1,1]=a*b-sum(o)-sum(v)
    def C(n,k):return comb(n,k) if 0<=k<=n else 0
    def score(N,h,H):
        if h<2:return 0
        f={2:4,3:3,4:0}.get(h,4*(4-h)) if H else 3-h
        if 2*h<=N+1:return f
        d=N-h;rhs=4*N if H else 3
        low=f+(4 if H else 1)*h*d-(5 if H else 2)*C(d,2)
        return f-(low-rhs if d<=(2 if H else 0) or low>rhs else 0)
    for s,i,j,H in product(range(2),range(a+1),range(b+1),range(2)):
        N=s+i+j
        if N<(6 if H else 3):continue
        val=sum(n*C(r,x)*C(a-r,i-x)*C(u,y)*C(b-u,j-y)*score(N,e*s+x+y,H)
            for (e,r,u),n in M.items() for x in range(min(i,r)+1) for y in range(min(j,u)+1))
        if val<C(a,i)*C(b,j)*(4*N if H else 3):return False,False
    for w in ((4,0,3),(11,0,7),(10,7,0),(7,0,9),(0,127,138),(2,1,0)):
        D=w[0]+a*w[1]+b*w[2]
        val=0
        for z,n in M.items():
            s=sum(x*y for x,y in zip(z,w))
            if n and 3*s>2*D:break
            m=max(y for x,y in zip(z,w) if x)
            val+=n*(s*s-max(0,2*m-s)**2)
        else:
            if 9*val<12*D**2:return True,False
    return True,True

for u,v in ((7,3),(6,4),(5,5)):
    B=[(0,i) for i in range(u)]+[(1,j) for j in range(v)]
    slopes=Counter(j-i for i in range(u) for j in range(v))
    single=sorted(s for s,k in slopes.items() if k==1)
    marked=sorted(slopes.keys()-set(single))
    assert len(single)==2 and len(marked)==7
    counts=[]
    for d in single:
        i0=next(i for i in range(u) if i+d in range(v))
        T=None
        for e in sorted(marked,key=lambda e:abs(d-e)):
            # Finite red point (t,i0+d*t); membership in a marked line
            # through (x,y) forces t=(y-i0-e*x)/(d-e).
            hits=Counter(F(y-i0-e*x,d-e) for x,y in B)
            keep={t for t,k in hits.items() if k==1 and t not in (0,1)}
            T=keep if T is None else T&keep
        counts.append(len(T))
    print("blue columns",u,v,"slope multiplicities",list(sorted(slopes.items())),
          "possible red owners by extreme",counts)
    for p,o in (((7,2),(2,)*14),((7,1,1),(2,)*15),((7,1,1),(3,)+(2,)*12)):
        print("  red",p,dict(Counter(o)),"passes averaged / weighted screens",
              profile_pass(9,10,p,o,(u,v),(2,)*(u*v)),flush=True)
```
