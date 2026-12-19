```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from time import monotonic
import signal
import numpy as np
from pysat.solvers import Solver

def ids(m):
    while m:
        h=m&-m
        yield h.bit_length()-1
        m^=h

def full(n,L):
    return tuple(L)+tuple(s for i,j in combinations(range(n),2)
        if not any((s:=(1<<i)|(1<<j))&l==s for l in L)) if L else tuple(
            (1<<i)|(1<<j) for i,j in combinations(range(n),2))

def signature(n,L):
    return tuple((i==0,tuple(sorted((l&1,l.bit_count()) for l in L if l>>i&1)))
                 for i in range(n))

def permmap(g):
    v=[0]
    for j in g: v += [m|(1<<j) for m in v]
    return v

def iso(L,M,u,v):
    groups=[[i for i in range(len(u)) if u[i]==c] for c in sorted(set(u))]
    targets=[[i for i in range(len(v)) if v[i]==u[g[0]]] for g in groups]
    order=sum(groups,[])
    for blocks in product(*(permutations(t) for t in targets)):
        g=[0]*len(u)
        for i,j in zip(order,(j for t in blocks for j in t)): g[i]=j
        if all(sum(1<<g[i] for i in ids(l)) in M for l in L): return True
    return False

@lru_cache(None)
def geometries(k):
    if k==1: return ((),)
    groups=defaultdict(list)
    for old in geometries(k-1):
        L=full(k,old)
        def extend(i,used,C):
            big=tuple(sorted([l for l in old if l not in C]+[l|(1<<k) for l in C]))
            u=signature(k+1,big)
            if u[-1]==max(u[1:]):
                bucket=groups[tuple(sorted(u))]
                if all(not iso(big,M,u,v) for M,v in bucket):
                    bucket.append((set(big),u))
            for j in range(i,len(L)):
                if not L[j]&used: extend(j+1,used|L[j],C+(L[j],))
        extend(0,0,())
    return tuple(tuple(sorted(L)) for g in groups.values() for L,_ in g)

@lru_cache(None)
def shapes(k,op):
    out=[]
    for big in geometries(k):
        L=full(k+1,big)
        C=tuple(m>>1 for m in L if m&1)
        S=tuple(m>>1 for m in L if not m&1)
        d=tuple(sum(m>>i&1 for m in S) for i in range(k))
        if len(S)<op or max(d)>op-2 or sum(d)>k*op-2*op: continue
        if sum(3-m.bit_count() for m in L)<3 and len(L)>1: continue
        out.append((C,S,d,sum(d)))
    return out

@lru_cache(None)
def profile(a,b):
    return tuple((r,s,p) for r in range(a+1) for s in range(b+1) for p in (0,1)
                 if r+s+p>=3)

def ch(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def contribution(a,b,i,j,k):
    # Sum Melchior contributions over all restrictions keeping r red, s blue,
    # and optionally p. Add N for each entirely collinear restriction:
    # its actual discounted sum is 3-N, not at least 3.
    result=[]
    for r,s,p in profile(a,b):
        N=r+s+p
        v=N*ch(i,r)*ch(j,s)*(not p or k)
        for h in range(max(0,r+i-a),min(r,i)+1):
            t1=ch(i,h)*ch(a-i,r-h)
            for u in range(max(0,s+j-b),min(s,j)+1):
                t=h+u+p*k
                if t>=2: v+=t1*ch(j,u)*ch(b-j,s-u)*(3-t)
        result.append(v)
    return np.array(result,dtype=np.int64)

def spectrum(a,b,T,side):
    cls,stars,ds,e=T
    ordinary=contribution(a,b,1,1,0)
    v=-e*ordinary
    for m in cls:
        z=m.bit_count()
        v=v+contribution(a,b,0 if side else z,z if side else 0,1)
    for m in stars:
        z=m.bit_count()
        v=v+contribution(a,b,1 if side else z,z if side else 1,0)
    return v

@lru_cache(None)
def swaps(k,C,S):
    out=[]
    for i,j in combinations(range(k),2):
        def sw(m): return m^((1<<i)|(1<<j)) if (m>>i^m>>j)&1 else m
        if all(sw(c) in C for c in C) and all(sw(s) in S for s in S):
            out.append((i,j,tuple(S.index(sw(s)) for s in S)))
    return out

@lru_cache(None)
def brackets(n):
    D={}
    for v,(i,j,k) in enumerate(combinations(range(n),3),1):
        for x,y,z in ((i,j,k),(j,k,i),(k,i,j)):
            D[x,y,z]=1<<v
            D[x,z,y]=(1<<v)|1
    return D

@lru_cache(maxsize=16384)
def lineeq(n,l):
    P=list(combinations(ids(l),2))
    E=list(ids(((1<<n)-1)^l))
    if len(P)<2 or len(E)<2: return ()
    D=brackets(n); i,j=P[0]; z=E[0]
    return tuple(D[i,j,z]^D[x,y,z]^D[i,j,w]^D[x,y,w] for x,y in P[1:] for w in E[1:])

def addline(bs,eq,why):
    for x in eq:
        w=why
        while x>1:
            h=x.bit_length()-1
            prev=bs.get(h)
            if prev is None:
                bs[h]=(x,w)
                break
            x^=prev[0]; w|=prev[1]
        if x==1: return w

def orient(n,L,bs):
    D=dict(brackets(n))
    for l in L:
        for t in permutations(ids(l),3): D[t]=None
    # Express all nonzero signs in free parity coordinates.
    for h in sorted(bs):
        row=bs[h][0]^(1<<h)
        while row>1:
            idx=next((z for z in ids(row&~1) if z in reduced),None) if False else None
            break
    sub={}
    def red(x):
        y=x&1
        for h in ids(x&~1): y^=sub.get(h,1<<h)
        return y
    for h in sorted(bs): sub[h]=red(bs[h][0]^(1<<h))
    for t,x in D.items():
        if x is not None: D[t]=red(x)
    clauses=[[1]]
    aux=comb(n,3)+1
    @lru_cache(None)
    def lit(x):
        nonlocal aux
        if x&1: return -lit(x^1)
        if not x: return -1
        h=x&-x; u=h.bit_length()
        if x==h: return u
        v=lit(x^h); aux+=1; w=aux
        clauses.extend([[-u,-v,-w],[u,v,-w],[u,-v,w],[-u,v,w]])
        return w
    for s in range(n):
        for a,b,c,d in combinations((i for i in range(n) if i!=s),4):
            q=[]
            for i,j,k,l,v in ((a,b,c,d,0),(a,c,b,d,1),(a,d,b,c,0)):
                x,y=D[s,i,j],D[s,k,l]
                if x is not None and y is not None: q.append(x^y^v)
            if len(q)==1: return False
            if len(q)==2:
                z=q[0]^q[1]
                if z==0: return False
                if z!=1: clauses.append([lit(z)])
            if len(q)==3:
                x,y=q[0]^q[1],q[0]^q[2]
                if x==1 or y==1 or x^y==1: continue
                if x==y==0: return False
                clauses.append([lit(x),lit(y)])
    with Solver(name='g4',bootstrap_with=clauses) as so: return so.solve()

def pack(a,b,A,B,stats):
    n=a+b+1
    ac,ar,ad,_=A; bc,br,bd,_=B
    rows=[]; L=[]; VV={}; dec=[]; cells=[[] for _ in range(a*b)]
    centers=[[] for _ in range(a+b)]
    for side,(S,k,d,total) in enumerate(((ar,b,bd,a),(br,a,ad,b))):
        for h,m in enumerate(S):
            g=[]
            for i in range(k):
                if m.bit_count()>total-d[i]: continue
                v=len(L)+1
                VV[side,h,i]=v; dec.append((side,h,i)); g.append(v)
                centers[a+i if not side else i].append(v)
                L.append((m|(1<<(a+i))) if not side else ((m<<a)|(1<<i)))
                for j in ids(m): cells[j*b+i if not side else i*b+j].append(v)
            if not g: return
            rows.append(g)
    if not all(centers): return
    cnf=rows+centers
    for g in rows+cells: cnf.extend([[-u,-v] for u,v in combinations(g,2)])
    aux=len(L)
    for side,(k,C,S) in enumerate(((a,ac,ar),(b,bc,br))):
        for i,j,t in swaps(k,C,S):
            gate=None
            for v,(sd,h,l) in enumerate(dec,1):
                u=VV[(sd,t[h],l) if sd==side else (sd,h,j if l==i else i if l==j else l)]
                if v>=u: continue
                pre=[] if gate is None else [-gate]
                cnf.append(pre+[-v,u])
                aux+=1
                cnf.extend([pre+[v,u,aux],pre+[-v,-u,aux]])
                gate=aux
    p=1<<(n-1)
    fixedlines=[p|c for c in ac]+[p|(c<<a) for c in bc]
    base={}
    for m in fixedlines:
        if addline(base,lineeq(n,m),0) is not None: return
    with Solver(name='g4',bootstrap_with=cnf) as so:
        first=True
        while so.solve():
            model=so.get_model()
            sel=[v for v in range(1,len(L)+1) if model[v-1]>0]
            if first: stats['with_packing']+=1; first=False
            stats['packings_examined']+=1
            bs=base.copy(); bad=None
            for v in sorted(sel,key=lambda v:-L[v-1].bit_count()):
                bad=addline(bs,lineeq(n,L[v-1]),1<<v)
                if bad is not None: break
            if bad is not None:
                so.add_clause([-v for v in ids(bad)])
                continue
            stats['line_parity_pass']+=1
            lines=fixedlines+[L[v-1] for v in sel]
            if orient(n,lines,bs):
                stats['oriented']+=1
                if stats['oriented']<=5: print("ORIENTED",a,b,sorted(lines),flush=True)
            so.add_clause([-v for v in sel])

class Expired(Exception): pass
def stop(*unused): raise Expired
signal.signal(signal.SIGALRM,stop)
start=monotonic()
for a,b,cap in [(5,5,8),(5,6,8),(6,6,12),(6,7,18),(7,7,42),(6,8,8),(7,8,62),(8,8,120),(6,9,65),(7,9,80)]:
    sec=min(cap,int(287-(monotonic()-start)))
    if sec<=0: break
    signal.alarm(sec); t=monotonic(); stats=Counter(); status="complete"
    try:
        AT=shapes(a,b); BT=shapes(b,a)
        print("SHAPES",a,b,len(AT),len(BT),flush=True)
        if AT and BT:
            base=a*b*contribution(a,b,1,1,0)-np.array(
                [3*comb(a,r)*comb(b,s) for r,s,p in profile(a,b)],dtype=np.int64)
            BV=np.stack([spectrum(a,b,B,1) for B in BT])
            cost=np.array([T[3] for T in BT])
            feasible=[]
            for i,A in enumerate(AT):
                OK=(cost+A[3]<=a*b)&np.all(BV+(base+spectrum(a,b,A,0))>=0,axis=1)
                if a==b: OK[:i]=False
                feasible.extend((i,int(j)) for j in np.flatnonzero(OK))
            print("ALL_AVERAGED_MELCHIOR_PASS",a,b,len(feasible),flush=True)
            for i,j in feasible:
                pack(a,b,AT[i],BT[j],stats)
                stats["shape_pairs_finished"]+=1
    except Expired: status="partial"
    finally: signal.alarm(0)
    print("SIZES",a,b,status,dict(stats),round(monotonic()-t,2),flush=True)
```
