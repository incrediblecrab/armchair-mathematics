```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache, reduce
from operator import or_
from collections import defaultdict, Counter
from hashlib import sha256
from time import monotonic

# Verify the prerequisite used when a 2+3 biclique loses a vertex
# without losing domination. No prior four-vertex exclusion is assumed.
start=monotonic()
pairs=tuple(comb(range(4),2)); p5=tuple(comb(range(5),2))
P=tuple(permutations(range(4)))
shapes=[(15,0),(63,0),(7,1),(31,0),(30,0)]
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def code(h,S,E):
    return sum(1<<k for k,(i,j) in enumerate(E) if h[S[i]]>>S[j]&1)
def build(a,b):
    h=[1<<(i+4) for i in range(4)]+[1<<i for i in range(4)]
    for shift,m in [(0,a),(4,b)]:
        for k in bits(m):
            i,j=pairs[k];i+=shift;j+=shift
            h[i]|=1<<j;h[j]|=1<<i
    return tuple(h)
def add(h,m):
    return tuple(x|(((m>>i)&1)<<len(h)) for i,x in enumerate(h))+(m,)
def no6(h):
    def bad(v,f,d):
        return d==6 or any(bad(w,f&~h[v]&~(1<<v),d+1) for w in bits(f&h[v]))
    return not any(bad(v,((1<<len(h))-1)^(1<<v),1) for v in range(len(h)))
def rel(m,g):
    return sum(1<<pairs.index(tuple(sorted((g[i],g[j]))))
               for k,(i,j) in enumerate(pairs) if m>>k&1)
shape=[min(rel(m,g) for g in P) for m in range(64)]
def span(m):
    h=build(m,0)
    return any(all(h[i]>>j&1 for i in S for j in range(4) if j not in S)
               for t in (1,2) for S in comb(range(4),t))
assert set(shape[m] for m in range(64) if span(m))=={a for a,i in shapes}
one=defaultdict(set);two=defaultdict(lambda:defaultdict(set))
for path in permutations(range(6)):
    if path[0]>path[-1]:continue
    E={tuple(sorted(e)) for e in zip(path,path[1:])}
    ec=lambda ee:sum(1<<i for i,e in enumerate(ee) if e in E)
    one[ec(p5)].add(sum(1<<i for i in range(5) if (i,5) in E))
    if (4,5) in E:
        a,b=(sum(1<<i for i in range(4) if (i,j) in E) for j in (4,5))
        two[ec(pairs)][a].add(b)
assert sum(map(len,one.values()))==360 and sum(len(s) for t in two.values() for s in t.values())==120
@lru_cache(None)
def cols(n):
    f=(1<<(1<<n))-1
    return tuple((f//((1<<(1<<i))+1))<<(1<<i) for i in range(n))
@lru_cache(maxsize=1800)
def ranges(n,S):
    u=[(1<<(1<<n))-1]
    for i in S:u=[x&~cols(n)[i] for x in u]+[x&cols(n)[i] for x in u]
    return u
def types(h,base=None):
    n=len(h)
    if base is None:
        t=reduce(or_,cols(n)[:4]);ss=comb(range(n),5)
    else:
        t=base|(base<<(1<<(n-1)));ss=(s+(n-1,) for s in comb(range(n-1),4))
    for S in ss:
        bad=one.get(code(h,S,p5))
        if bad:
            v=ranges(n,S)
            for x in bad:t&=~v[x]
    return t
@lru_cache(None)
def triples(n):
    c=tuple(cwr(range(n),3))
    return c,{x:i for i,x in enumerate(c)}
def solve(h,t,req,known):
    n=len(h);allnamed=(1<<n)-1;cc,ix=triples(n)
    cl=[x|(1<<i) for i,x in enumerate(h)]
    ob=[]
    for S in comb(range(n),4):
        if known and shape[code(h,S,pairs)] in known and reduce(or_,(cl[i] for i in S))==allnamed:
            opts=t&~reduce(or_,(cols(n)[i] for i in S))
            if not opts:return ("dom",S)
            ob.append(("D",S,opts<<n))
    opt={m:t for m in bits(t)}
    for S in comb(range(n),4):
        dd=two.get(code(h,S,pairs))
        if dd:
            v=ranges(n,S)
            for a,bs in dd.items():
                ban=reduce(or_,(v[b] for b in bs))
                for m in bits(t&v[a]):opt[m]&=~ban
    N=[x|((t&cols(n)[i])<<n) for i,x in enumerate(cl)]
    N += [m|(opt[m]<<n) if m in opt else 0 for m in range(1<<n)]
    allv=allnamed|(t<<n)
    T=[allv&~(N[a]|N[b]|N[c]) for a,b,c in cc]
    clist=[tuple(bits(x)) for x in cl]
    dest=[sorted({ix[tuple(sorted(d))] for d in product(*(clist[i] for i in C))}) for C in cc]
    for step in range(1000):
        for C,r in req:
            if not T[ix[C]]&(1<<r):return ("req",step,C,r)
        if 0 in T:return ("open",step,cc[T.index(0)])
        def dil(x):
            z=0
            for i in bits(x):
                z|=N[i]
                if z==allv:break
            return z
        cache={x:dil(x) for x in set(T)}
        D=[cache[x] for x in T]
        new=[]
        for x,ds in zip(T,dest):
            for d in ds:
                x&=D[d]
                if not x:break
            new.append(x)
        if new==T:break
        T=new
    else: raise RuntimeError("no fixed point")
    established=defaultdict(int)
    for C,r in req:established[C]|=1<<r
    obs=ob[:]
    for C,r in req:
        for j in dest[ix[C]]:
            key=cc[j];row=T[j]&N[r]
            if not row&established[key]:obs.append(("M",(C,r,key),row))
    for C,row in zip(cc,T):
        if not row&established[C]:obs.append(("O",C,row))
    if not obs:return ("unresolved",)
    def cost(o):
        kind,w,row=o
        return (row.bit_count(),bool(row&allnamed),{"D":0,"M":1,"O":2}[kind],w)
    return ("branch",*min(obs,key=cost))
def prove(h,t,req,known,lim,records,steps=0):
    if monotonic()-start>235 or lim[0]<=0 or len(h)>13 or steps>11:
        records.append(("cut",));return False
    lim[0]-=1
    z=solve(h,t,req,known)
    if z[0]!="branch":
        records.append(z);return z[0]!="unresolved"
    _,kind,w,row=z
    opts=tuple(bits(row));n=len(h)
    records.append(("branch",kind,w,tuple(("old",i) if i<n else ("new",i-n) for i in opts)))
    if len(opts)>16:
        records.append(("cutwidth",));return False
    for v in opts:
        r=min(v,n);rr=req if kind=="D" else req+((w if kind=="O" else w[2],r),)
        if v<n:
            closed=prove(h,t,rr,known,lim,records,steps+1)
        else:
            hh=add(h,v-n)
            assert no6(hh)
            closed=prove(hh,types(hh,t),rr,known,lim,records,steps+1)
        if not closed:return False
    return True
known=set();summary=Counter();audit=[]
for a,vac in shapes:
    roots=[]
    for b in range(64):
        if any(not (b>>k&1) for k,(i,j) in enumerate(pairs) if vac in (i,j)):continue
        if b!=min(rel(b,g) for g in P if rel(a,g)==a and g[vac]==vac):continue
        h=build(a,b)
        if no6(h):roots.append(b)
    print("core",a,"vacancy",vac,"private masks",roots,flush=True)
    successes=0
    for b in roots:
        h=build(a,b)
        req=tuple((tuple(j for j in range(4) if i!=j),4+i) for i in range(4))
        t=types(h);rec=[]
        ok=prove(h,t,req,known,[160],rec)
        successes+=ok
        c=Counter(z[0] for z in rec)
        summary.update(c);audit.append((a,vac,b,rec))
        print(" ",b,"closed" if ok else "unresolved",dict(c),flush=True)
    if successes==len(roots):known.add(a)
print("independently eliminated core shapes:",sorted(known))
print("root cases",len(audit),"tree records",dict(summary))
print("preorder transcript SHA256:",sha256(repr(audit).encode("ascii")).hexdigest())
print("seconds",round(monotonic()-start,2))
```
