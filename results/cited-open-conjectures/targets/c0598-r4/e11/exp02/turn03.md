```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver

E = [p for p in combinations(range(6), 2) if p[0]//2 != p[1]//2]
v,x,y = 12,13,14
X,Y,Q = range(15,19),range(19,22),range(22,28)
n = 28
ALL = (1<<n)-1
CORE = (1<<12)-1
H = ALL ^ (7<<12)
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m^=b
def comps(a,m):
    out=[]
    while m:
        c=m&-m; todo=c
        while todo:
            b=todo&-todo; todo^=b
            z=a[b.bit_length()-1]&m&~c
            todo|=z; c|=z
        out.append(c); m^=c
    return out

def w3(a):
    cl=[m|(1<<i) for i,m in enumerate(a)]
    c=np.array(cl,dtype=np.uint32)
    nbr=[list(bits(m)) for m in cl]
    lut=np.zeros((4,256),dtype=np.uint32)
    for k in range(4):
        for m in range(1,256):
            b=m&-m; j=8*k+b.bit_length()-1
            lut[k,m]=int(lut[k,m-b]) | (cl[j] if j<n else 0)
    W=ALL&~(c[:,None,None]|c[None,:,None]|c[None,None,:])
    ix=tuple(np.array(t) for t in zip(*combinations_with_replacement(range(n),3)))
    D=0
    for d in comps(a,H&~cl[x]):
        if d&a[y]: D|=d
    hist=[]
    while True:
        row=W[ix]
        hist.append((int(np.count_nonzero(row)),int(W[v,x,x]).bit_count(),
                     (int(W[v,x,x])&D).bit_count()))
        pre=lut[0,W&255]|lut[1,(W>>8)&255]|lut[2,(W>>16)&255]|lut[3,W>>24]
        for ax in range(3):
            t=np.moveaxis(pre,ax,0)
            pre=np.moveaxis(np.stack([np.bitwise_and.reduce(t[js],axis=0) for js in nbr]),0,ax)
        Z=W&pre
        if np.array_equal(Z,W): return hist
        W=Z

def run(xy,seconds):
    start=monotonic()
    var={}; fixed={}; nv=0
    def key(i,j): return (i,j) if i<j else (j,i)
    for i,j in combinations(range(n),2):
        f=None
        if j<12: f=set(E[i]).isdisjoint(E[j])
        elif j<=14:
            if i<12: f=(j!=v and 0 in E[i])
            else: f=(i==v or xy==1)
        elif i==v: f=False
        elif i in (x,y) and j not in Q: f=(j in X if i==x else j in Y)
        if f is None: nv+=1; var[i,j]=nv
        else: fixed[i,j]=bool(f)
    s=Solver(name="g4")
    for j in Q:
        p,q=var[x,j],var[y,j]
        s.add_clause([-p,q]); s.add_clause([p,-q])
    # Order the six shared/neutral slots, shared first; no count is prescribed.
    for i,j in zip(Q,list(Q)[1:]): s.add_clause([var[x,i],-var[x,j]])
    for p in range(1,nv+1): s.add_clause([p,-p])
    seen=set(); ctr=Counter(); examples=[]; clean=Counter()
    def block(conds):
        clause=set()
        for i,j,val in conds:
            k=key(i,j)
            if k in fixed:
                assert fixed[k]==val
            else:
                clause.add(-var[k] if val else var[k])
        k=tuple(sorted(clause))
        if k in seen: return False
        seen.add(k); s.add_clause(list(k)); return True

    def add_paths(a,limit):
        found=0
        def walk(path,avail):
            nonlocal found
            if len(path)==6:
                if path[0]<path[-1]:
                    cond=[(path[i],path[j],j==i+1) for i,j in combinations(range(6),2)]
                    found+=int(block(cond))
                return
            u=path[-1]
            for w in bits(a[u]&avail):
                walk(path+[w],avail&~(a[u]|(1<<w)))
                if found>=limit: return
        for i in range(n):
            walk([i],ALL^(1<<i))
            if found>=limit: break
        return found

    def guard_cuts(a,limit):
        cl=[m|(1<<i) for i,m in enumerate(a)]
        pairs=sorted(combinations(range(n),2),key=lambda p:-(cl[p[0]]|cl[p[1]]).bit_count())
        anchors=[(x,y),(x,),(y,)]+[(i,) for i in range(n) if i not in (x,y)]+pairs
        made=0
        for g in anchors:
            cover=0
            for i in g: cover |= cl[i]
            cs=comps(a,ALL^cover); dom=[]
            for h in cs:
                if len(g)==2:
                    d=next(((i,) for i in range(n) if not h&~cl[i]),None)
                else:
                    d=next((p for p in pairs if not h&~(cl[p[0]]|cl[p[1]])),None)
                if d is None: break
                dom.append(d)
            else:
                cond=[]
                def witness(j,occupied):
                    if j in occupied: return
                    opts=[i for i in occupied if a[j]>>i&1]
                    i=min(opts,key=lambda i:key(i,j) not in fixed)
                    cond.append((i,j,True))
                for j in bits(cover): witness(j,g)
                for k,(h,d) in enumerate(zip(cs,dom)):
                    for j in bits(h): witness(j,d)
                    for h2 in cs[:k]:
                        cond.extend((i,j,False) for i in bits(h) for j in bits(h2))
                if block(cond):
                    ctr["guard"+str(len(g))]+=1; made+=1
                if made>=limit: break
        return made
    status="time cap"
    while monotonic()-start<seconds:
        s.conf_budget(3000)
        sat=s.solve_limited()
        if sat is None: continue
        if not sat: status="UNSAT"; break
        model=set(s.get_model())
        a=[0]*n
        for (i,j),val in list(fixed.items())+[(k,p in model) for k,p in var.items()]:
            if val: a[i]|=1<<j; a[j]|=1<<i
        ctr["models"]+=1
        hs=comps(a,H)
        if len(hs)>1:
            for h in hs:
                if not h&CORE:
                    if block((i,j,False) for i in bits(h) for j in bits(H^h)):
                        ctr["H cut"]+=1
        paths=add_paths(a,32); ctr["path clauses"]+=paths
        if not paths and len(hs)==1:
            ctr["legal connected"]+=1
            if ctr["legal connected"]<=10:
                z=w3(a); clean[tuple(z[-1])]+=1
                if len(examples)<2: examples.append((a,z))
        g=guard_cuts(a,24)
        if not paths and len(hs)==1 and not g:
            z=w3(a)
            ctr["passed all fixed-guard domination cuts"]+=1
            if len(examples)<6: examples.append((a,z))
            if z[-1][0]:
                print("NONZERO full fixed point",xy,a,z,flush=True)
                if z[-1][0]==n*(n+1)*(n+2)//6:
                    status="candidate"; break
            block((i,j,bool(a[i]>>j&1)) for i,j in var)
    s.delete()
    print("xy,status,counters,first exact fixed points:",xy,status,dict(ctr),dict(clean),flush=True)
    for a,z in examples: print("adjacency masks; (nonempty W3 rows, root size, touched root size) by round:",a,z,flush=True)

# First check actual completions independently of the SAT search. Each private
# group is independent. Neutral slots copy a specified nonstar core vertex as
# false twins; private slots copy the core incidences of an x- or y-only type.
for xy in (0,1):
    for Xcore,Ycore in ((0,0),(4095,4095),(15,15)):
        a=[0]*n
        def put(i,j):
            a[i]|=1<<j; a[j]|=1<<i
        typ={i:i for i in range(12)}
        typ.update({j:4+t for t,j in enumerate(Q)})
        for i,j in combinations(typ,2):
            if set(E[typ[i]]).isdisjoint(E[typ[j]]): put(i,j)
        put(v,x); put(v,y)
        if xy: put(x,y)
        for i in typ:
            if 0 in E[typ[i]]: put(i,x); put(i,y)
        for g,L,mask in ((x,X,Xcore),(y,Y,Ycore)):
            for j in L:
                put(g,j)
                for i,t in typ.items():
                    if mask>>t&1: put(i,j)
        for i,j in ((15,19),(16,20),(17,21),(18,19)): put(i,j)
        def paths(last,remain,k):
            if k==1:return 1
            return sum(paths(j,remain&~(a[last]|(1<<j)),k-1) for j in bits(a[last]&remain))
        p6=sum(paths(i,ALL^(1<<i),6) for i in range(n))//2
        print("explicit xy,Xcore,Ycore,P6,H components,W3:",xy,Xcore,Ycore,p6,len(comps(a,H)),w3(a),flush=True)
for xy in (0,1): run(xy,108)
```
