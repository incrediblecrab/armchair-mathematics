```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from pysat.solvers import Solver
import time, signal

def bits(m):
    while m:
        h=m&-m
        yield h.bit_length()-1
        m^=h

def full_lines(n,big):
    return tuple(big)+tuple((1<<i)|(1<<j) for i,j in combinations(range(n),2)
        if not any((s>>i)&(s>>j)&1 for s in big))

# Build one-color geometries with the marked point 0, up to isomorphism.
# When adding a point, the old lines extended by it must be disjoint;
# all other new lines are ordinary. Keep a maximal-signature added point.
def sig(n,big):
    return tuple((i==0,tuple(sorted(((s&1,s.bit_count()) for s in big if s>>i&1))))
                 for i in range(n))

def maps(u,v):
    groups=defaultdict(list)
    targets=defaultdict(list)
    for i,c in enumerate(u): groups[c].append(i)
    for i,c in enumerate(v): targets[c].append(i)
    if groups.keys()!=targets.keys() or any(len(g)!=len(targets[c]) for c,g in groups.items()):
        return
    order=sum(groups.values(),[])
    for blocks in product(*(permutations(targets[c]) for c in groups)):
        p=[0]*len(u)
        for i,j in zip(order,(v for block in blocks for v in block)):
            p[i]=j
        yield p

def img(m,p):
    return sum(1<<p[i] for i in bits(m))

def same(big,other,u,v):
    target=set(other)
    return any(all(img(s,p) in target for s in big) for p in maps(u,v))

geoms={1:[()]}
def geometries(k):
    if k in geoms: return geoms[k]
    prev=geometries(k-1)
    n=k+1
    groups=defaultdict(list)
    for old in prev:
        L=full_lines(k,old)
        def extend(start,occ,chosen):
            big=tuple(sorted([s for s in old if s not in chosen]+[s|(1<<k) for s in chosen]))
            u=sig(n,big)
            if u[-1]==max(u[1:]):
                bucket=groups[tuple(sorted(u))]
                if all(not same(big,other,u,v) for other,v in bucket):
                    bucket.append((big,u))
            for i in range(start,len(L)):
                if not L[i]&occ:
                    extend(i+1,occ|L[i],chosen+(L[i],))
        extend(0,0,())
    geoms[k]=[big for g in groups.values() for big,_ in g]
    return geoms[k]

@lru_cache(None)
def templates(k,op):
    out=[]
    for big in geometries(k):
        L=full_lines(k+1,big)
        cls=tuple(s>>1 for s in L if s&1)
        stars=tuple(s>>1 for s in L if not s&1)
        d=tuple(sum((s>>i)&1 for s in stars) for i in range(k))
        if len(stars)<op or max(d)>op-2 or sum(d)>k*op-2*op: continue
        if sum(3-s.bit_count() for s in L)<3 and len(L)>1: continue
        out.append((cls,stars,d,sum(d)))
    return out

@lru_cache(None)
def line_eq(n,S):
    # For any two ordered pairs on one line, their cross products are
    # proportional. Their determinant-sign ratios agree at all outside points.
    P=list(combinations(bits(S),2))
    outside=list(bits(((1<<n)-1)^S))
    if len(P)<2 or len(outside)<2: return ()
    ids=triple_ids(n)
    def bracket(pair,y):
        i,j=pair
        return (1<<ids[tuple(sorted((i,j,y)))]) ^ ((int(i>y)+int(j>y))&1)
    p=P[0]; z=outside[0]
    return tuple(bracket(p,z)^bracket(q,z)^bracket(p,y)^bracket(q,y)
                 for q in P[1:] for y in outside[1:])

@lru_cache(None)
def triple_ids(n):
    return {t:i+1 for i,t in enumerate(combinations(range(n),3))}

def addline(basis,eq,why):
    for x in eq:
        proof=why
        while x>1:
            h=x.bit_length()-1
            prev=basis.get(h)
            if prev is None:
                basis[h]=(x,proof)
                break
            x^=prev[0]
            proof|=prev[1]
        if x==1: return proof
    return None

@lru_cache(None)
def twin_swaps(k,cls,stars):
    C=set(cls); T=set(stars); out=[]
    for i,j in combinations(range(k),2):
        def sw(m):
            return m^((1<<i)|(1<<j)) if ((m>>i)^(m>>j))&1 else m
        if all(sw(s) in C for s in C) and all(sw(s) in T for s in T):
            out.append((i,j))
    return out

def test_pair(a,b,A,B,stats,example_limit=2):
    ac,ar,ad,ae=A; bc,br,bd,be=B
    if ae+be>a*b: return
    mel=a*b-a-b+2*(len(ac)+len(bc)+len(ar)+len(br)-ae-be)
    if mel<3: return
    stats["shape_pairs_after_Melchior"]+=1
    n=a+b+1
    req=[]; lines=[]; choices=[]; cells=[[] for _ in range(a*b)]
    centers=[[] for _ in range(a+b)]
    slots={}
    for side,(src,dst,cap,total) in enumerate(((ar,b,bd,a),(br,a,ad,b))):
        for j,s in enumerate(src):
            group=[]
            for i in range(dst):
                if s.bit_count()>total-cap[i]: continue
                v=len(lines)+1
                group.append(v)
                lines.append((s|(1<<(a+i))) if not side else ((s<<a)|(1<<i)))
                choices.append((side,j,i)); slots[side,j,i]=v
                centers[a+i if not side else i].append(v)
                for leaf in bits(s):
                    cells[leaf*b+i if not side else i*b+leaf].append(v)
            if not group: return
            req.append(group)
    if not all(centers): return
    cnf=req+centers
    for g in req+cells:
        cnf.extend([[-x,-y] for x,y in combinations(g,2)])
    # Lex-leader symmetry breaking for independently interchangeable points.
    V=len(lines)
    for side,(k,cls,stars) in enumerate(((a,ac,ar),(b,bc,br))):
        for i,j in twin_swaps(k,cls,stars):
            def sw(s):
                return s^((1<<i)|(1<<j)) if ((s>>i)^(s>>j))&1 else s
            wt=[stars.index(sw(s)) for s in stars]
            dif=[]
            for v,(sd,h,l) in enumerate(choices,1):
                key=(sd,wt[h],l) if sd==side else (sd,h,j if l==i else i if l==j else l)
                u=slots[key]
                if v<u: dif.append((v,u))
            # For an involution only the earlier variable of each swapped
            # pair can be the first differing coordinate.
            gate=None
            for v,u in dif:
                cnf.append(([] if gate is None else [-gate])+[-v,u])
                V+=1
                if gate is None:
                    cnf.extend([[v,u,V],[-v,-u,V]])
                else:
                    cnf.extend([[-gate,v,u,V],[-gate,-v,-u,V]])
                gate=V
    fixed={}
    p=1<<(n-1)
    for s in [p|s for s in ac]+[p|(s<<a) for s in bc]:
        if addline(fixed,line_eq(n,s),0) is not None: return
    with Solver(name='g4',bootstrap_with=cnf) as solver:
        first=True
        while solver.solve():
            model=solver.get_model()
            sel=[v for v in range(1,len(lines)+1) if model[v-1]>0]
            if first: stats["shape_pairs_with_packing"]+=1; first=False
            stats["SAT_packings_examined"]+=1
            bs=fixed.copy()
            bad=None
            for v in sorted(sel,key=lambda v:-lines[v-1].bit_count()):
                bad=addline(bs,line_eq(n,lines[v-1]),1<<v)
                if bad is not None: break
            if bad is not None:
                solver.add_clause([-v for v in bits(bad)])
            else:
                stats["parity_survivors"]+=1
                if stats["parity_survivors"]<=example_limit:
                    print("SURVIVOR",a,b,"classes",ac,bc,"lines",
                          sorted(lines[v-1] for v in sel),flush=True)
                solver.add_clause([-v for v in sel])

class Expired(Exception): pass
def stop(*unused): raise Expired
signal.signal(signal.SIGALRM,stop)
start=time.monotonic()
for a,b,cap in [(5,5,8),(6,6,16),(6,7,30),(7,7,150),(6,8,90),(7,8,75)]:
    elapsed=time.monotonic()-start
    sec=min(cap,int(284-elapsed))
    if sec<=0: break
    signal.alarm(sec); t=time.monotonic(); stats=Counter(); status="complete"
    try:
        AA=templates(a,b); BB=templates(b,a)
        print("TEMPLATES",a,b,len(AA),len(BB),"all_marked",len(geoms[a]),len(geoms[b]),flush=True)
        for i,A in enumerate(AA):
            for B in (BB[i:] if a==b else BB):
                test_pair(a,b,A,B,stats)
            stats["first_shapes_finished"]+=1
    except Expired: status="partial"
    finally: signal.alarm(0)
    print("SIZES",a,b,status,dict(stats),"seconds",round(time.monotonic()-t,2),flush=True)
```
