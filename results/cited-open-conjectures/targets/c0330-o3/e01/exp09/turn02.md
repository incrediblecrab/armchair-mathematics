```python
from itertools import combinations
from functools import lru_cache
from collections import Counter

# Allow an arbitrary s-clique C, with arbitrary joins from each of its
# vertices to the four residual roles x,y,z,D. D is qK2, x-y-z is open,
# and D can be joined to ANY subset J of {x,y,z}. This tests a superset
# of both label models, also allowing arbitrarily many center bags.
def verts(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def role(v):
    return min(v,3)

def redge(J,a,b):
    if a>b:
        a,b=b,a
    if b<3:
        return b-a==1
    if a<3:
        return bool(J>>a&1)
    return (a-3)//2==(b-3)//2

def Rcliques(J,q):
    N=3+2*q
    out=[]
    for k in range(5):  # omega(P3)+omega(qK2) <= 4
        for A in combinations(range(N),k):
            if all(redge(J,a,b) for a,b in combinations(A,2)):
                out.append((A, sum(1<<i for i in {role(v) for v in A})))
    return out

@lru_cache(None)
def caps(J):
    cs=Rcliques(J,1)
    return tuple(max(len(A) for A,_ in cs if
                     all(v!=r and redge(J,v,r) for v in A)) for r in range(4))

def types(cap):
    # A center's type is the mask of residual roles it misses. Omit
    # type zero (universal); enumerate multisets of nonzero types.
    def rec(t, left, prefix):
        if t==16:
            yield prefix
            return
        I=list(verts(t))
        for k in range(1+min(left[i] for i in I)):
            yield from rec(t+1,tuple(h-k if t>>i&1 else h for i,h in enumerate(left)),
                           prefix+(t,)*k)
    return rec(1,cap,())

@lru_cache(None)
def checks(J,many):
    # Every missing edge must have a common s-clique. For a chosen
    # residual clique A, all compatible center vertices can be taken.
    q=1+int(many)
    cs=Rcliques(J,q)
    N=3+2*q
    rows=set()
    for x,y in combinations(range(N),2):
        if redge(J,x,y):
            continue
        T=1<<role(x) | 1<<role(y)
        rows.add((0,tuple(sorted({(T|M,len(A)) for A,M in cs
                                   if all(v not in (x,y) and redge(J,v,x) and
                                          redge(J,v,y) for v in A)}))))
    for t in range(1,16):
        for r in verts(t):
            rows.add((t,tuple(sorted({((1<<r)|M,len(A)) for A,M in cs
                                      if not M&t and all(v!=r and redge(J,v,r)
                                                        for v in A)}))))
    return tuple(rows)

def fits(E):
    if len(E)<=2:
        return True
    if len(E)!=3:
        return False
    deg=Counter(v for a,b in E for v in (a,b))
    return sorted(deg.values())==[1,1,2,2]

@lru_cache(None)
def subsets(q,marks):
    # Mark components incident with an insertion. Other matching
    # components are specified only by counts used once and twice.
    marked=sorted({(v-3)//2 for v in marks if v>=3})
    named=[v for i in marked for v in (3+2*i,4+2*i)]
    other=[i for i in range(q) if i not in marked]
    D=[]
    for k in range(min(4,len(named))+1):
        for sel in combinations(named,k):
            for d in range((4-k)//2+1):
                for a in range(4-k-2*d+1):
                    if d+a<=len(other):
                        D.append(sel+tuple(v for i in other[:d] for v in (3+2*i,4+2*i))
                                 +tuple(3+2*i for i in other[d:d+a]))
    return tuple(tuple(verts(p))+ds for p in range(8) for ds in D
                 if p.bit_count()+len(ds)>=4)

@lru_cache(None)
def patterns(J,q,e):
    # A set of s+4 vertices contains the target iff its missing edges
    # embed in P4 (= complement of P4 on four vertices), plus isolates.
    # Such a set uses <=4 D vertices, even with one inserted edge.
    out=[]
    for A in subsets(q,tuple(v for v in e if v>=3)):
        E=tuple((a,b) for a,b in combinations(sorted(A),2)
                if (a,b)!=e and not redge(J,a,b))
        if not fits(E):
            continue
        T=sum(1<<r for r in {role(v) for v in A})
        miss=tuple(sum(1<<v for v in A if t>>role(v)&1) for t in range(16))
        out.append((len(A)-4,T,E,miss))
    return tuple(out)

def target(J,q,C,loss,e=()):
    # d=|A|-4 of the s center vertices must be OMITTED. Among the
    # retained incompatible centers there can be at most 3-|E|.
    for d,T,E,miss in patterns(J,q,e):
        if d>len(C):
            continue
        b=loss[T]
        special=bool(e and e[0]<0)
        if special:
            t,r=-e[0],e[1]
            b-=int(miss[t]==1<<r)
        if b<=d:
            return True
        keep=b-d
        if keep>3-len(E):
            continue
        masks=[miss[t] for t in C]
        if special:
            masks[C.index(t)] &= ~(1<<r)
        nonzero=[m for m in masks if m]
        for rows in combinations(nonzero,keep):
            if len(E)+sum(m.bit_count() for m in rows)>3:
                continue
            extra=tuple((20+i,v) for i,m in enumerate(rows) for v in verts(m))
            if fits(E+extra):
                return True
    return False

def missing(J,q,C):
    # First the distinguished closing edge, then all remaining orbits.
    yield (0,2),1
    for v in range(3):
        if not J>>v&1:
            yield (v,3),2*q
    if q>=2:
        yield (3,5),2*q*(q-1)
    for t,m in Counter(C).items():
        for r in verts(t):
            yield (-t,r), m*(2*q if r==3 else 1)

def run():
    totals=Counter()
    stats={q:Counter() for q in range(1,7)}
    best=None
    for J in range(8):
        for C0 in types(caps(J)):
            # Proof of cap: if h centers miss role v and h>0, a nonedge
            # cv has at most s-h common centers, so h<=omega(R[N_R(v)]).
            # Pad to legal s=4 if needed. Adding further universal
            # vertices and increasing s equally preserves containment
            # and saturation (swap universal vertices into the center).
            totals["bounded center multisets"]+=1
            C=C0+(0,)*max(0,4-len(C0))
            loss=tuple(sum(bool(t&T) for t in C) for T in range(16))
            slope=2*(J.bit_count()-loss[8])
            intercept=-1-sum(loss[1<<i] for i in range(3))
            common={}
            for many in (False,True):
                common[many]=all(any(loss[M]<=h for M,h in opts)
                                  for t,opts in checks(J,many) if t==0 or t in C)
            for q,row in stats.items():
                diff=intercept+slope*q
                actual=q
                if diff>=0:
                    if q!=6 or slope>=0:
                        continue
                    actual+=diff//(-slope)+1
                row["strict"]+=1
                if not common[q>=2]:
                    continue
                row["common clique pass"]+=1
                if target(J,q,C,loss):
                    continue
                row["H-free"]+=1
                if not target(J,q,C,loss,(0,2)):
                    continue
                row["closure repaired"]+=1
                bad=[(e,m) for e,m in missing(J,q,C) if e!=(0,2)
                     and not target(J,q,C,loss,e)]
                if not bad:
                    print("CANDIDATE J,C,q,s,difference",J,C,actual,len(C),
                          intercept+slope*actual,flush=True)
                    row["SATURATED"]+=1
                elif actual==q:
                    key=(sum(m for e,m in bad),-len(C0),q,J,C)
                    if best is None or key<best[0]:
                        best=(key,diff,bad)
    print(totals)
    for q,r in stats.items():
        print(q if q<6 else ">=6",dict(r))
    print("closest closure repair passing common-clique test",best)
    # Independent baseline checks: all six cross edges between P3 and
    # one K2 work; closing P3 does not. After closing, its size is RHS.
    C=(0,)*4
    loss=(0,)*16
    print("control",target(0,1,C,loss),
          [(e,m,target(0,1,C,loss,e)) for e,m in missing(0,1,C)])
run()
```
