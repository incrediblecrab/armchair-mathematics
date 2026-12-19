```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations as perm, product
from functools import lru_cache, reduce
from operator import or_
from collections import Counter, defaultdict
from time import monotonic
start=monotonic()
A,B=(0,1),(2,3,4)
sh=((0,1),(2,3),(2,4),(3,4))
p5=tuple(comb(range(5),2))
p4=tuple(comb(range(4),2))
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
def graph(s,p):
    H=[0]*10
    for i,j in [*product(A,B),*((i,i+5) for i in range(5)),*(sh[k] for k in bits(s)),*((5+p5[k][0],5+p5[k][1]) for k in bits(p))]:
        H[i]|=1<<j
        H[j]|=1<<i
    return tuple(H)
def add(H,m):
    return tuple(x|(((m>>i)&1)<<len(H)) for i,x in enumerate(H))+(m,)
def no6(H):
    def ok(i,free,L):
        return L>1 and all(ok(j,free&~H[i]&~(1<<i),L-1) for j in bits(free&H[i]))
    return all(ok(i,((1<<len(H))-1)^(1<<i),6) for i in range(len(H)))
P=tuple(sum(1<<j for j in range(6) if abs(i-j)==1) for i in range(6))
assert not no6(P) and no6(tuple(x&31 for x in P[:5]))
def transform(g,ee):
    d=[ee.index(tuple(sorted((g[i],g[j])))) for i,j in ee]
    return [sum(1<<d[k] for k in bits(m)) for m in range(1<<len(ee))]
def seeds():
    ts=[(transform(a+b,sh),transform(a+b,p5)) for a in perm(A) for b in perm(B)]
    for s,p in product(range(16),range(1024)):
        orbit={(u[s],v[p]) for u,v in ts}
        if (s,p)==min(orbit):
            H=graph(s,p)
            if no6(H): yield s,p,len(orbit),H
single=defaultdict(set)
double=defaultdict(lambda:defaultdict(set))
for path in perm(range(6)):
    if path[0]>path[-1]: continue
    E={tuple(sorted(ij)) for ij in zip(path,path[1:])}
    single[sum(1<<i for i,ij in enumerate(p5) if ij in E)].add(sum(1<<i for i in range(5) if (i,5) in E))
    if (4,5) in E:
        e=sum(1<<i for i,ij in enumerate(p4) if ij in E)
        a,b=(sum(1<<i for i in range(4) if (i,j) in E) for j in (4,5))
        double[e][a].add(b)
assert sum(map(len,single.values()))==360 and sum(len(b) for d in double.values() for b in d.values())==120
@lru_cache(None)
def cols(n):
    full=(1<<(1<<n))-1
    return tuple((full//((1<<(1<<i))+1))<<(1<<i) for i in range(n))
@lru_cache(maxsize=6000)
def ranges(n,S):
    v=[(1<<(1<<n))-1]
    for i in S:
        c=cols(n)[i]
        v=[x&~c for x in v]+[x&c for x in v]
    return v
def edgecode(H,S,ee):
    return sum(1<<k for k,(i,j) in enumerate(ee) if H[S[i]]&(1<<S[j]))
def types(H,prior=None):
    n=len(H)
    if prior is None:
        t=reduce(or_,cols(n)[:5])
        subsets=comb(range(n),5)
    else:
        t=prior|(prior<<(1<<(n-1)))
        subsets=(S+(n-1,) for S in comb(range(n-1),4))
    for S in subsets:
        bad=single.get(edgecode(H,S,p5))
        if bad:
            v=ranges(n,S)
            for x in bad: t&=~v[x]
    return t
def pairadj(H,t):
    n=len(H)
    adj=[t]*(1<<n)
    for S in comb(range(n),4):
        d=double.get(edgecode(H,S,p4))
        if d:
            v=ranges(n,S)
            for a,bs in d.items():
                ban=reduce(or_,(v[b] for b in bs))
                for m in bits(t&v[a]): adj[m]&=~ban
    return adj
@lru_cache(None)
def triples(n):
    cc=list(cwr(range(n),3))
    return cc,{C:i for i,C in enumerate(cc)}
def game(H,t,check=False):
    n=len(H)
    N=[(x|(1<<i))|((t&cols(n)[i])<<n) for i,x in enumerate(H)]
    adj=pairadj(H,t)
    if check:
        ms=list(bits(t))
        for m in ms[::max(1,len(ms)//10)]:
            assert adj[m]==(types(add(H,m),t)>>(1<<n)) and adj[m]&(1<<m)
    N.extend(m|(adj[m]<<n) if (t>>m)&1 else 0 for m in range(1<<n))
    cc,ix=triples(n)
    allv=((1<<n)-1)|(t<<n)
    T=[allv&~(N[i]|N[j]|N[k]) for i,j,k in cc]
    cl=[tuple(bits(x|(1<<i))) for i,x in enumerate(H)]
    dst=[tuple({ix[tuple(sorted(d))] for d in product(cl[i],cl[j],cl[k])}) for i,j,k in cc]
    sizes=[sum(map(int.bit_count,T))]
    def dil(x):
        y=0
        for j in bits(x):
            y|=N[j]
            if y==allv: break
        return y
    while sizes[-1]:
        cache={x:dil(x) for x in set(T)}
        D=[cache[x] for x in T]
        out=[]
        for x,ds in zip(T,dst):
            for j in ds:
                x&=D[j]
                if not x: break
            out.append(x)
        T=out
        sizes.append(sum(map(int.bit_count,T)))
        if sizes[-1]==sizes[-2]: break
    return T,sizes
def biclique(H,S):
    for i in S:
        if all(j==i or H[i]&(1<<j) for j in S): return True
    for j in S[1:]:
        if all(H[i]&(1<<k) for i in (S[0],j) for k in S if k not in (S[0],j)): return True
    return False
def hardest4(H,t):
    n=len(H)
    named=(1<<n)-1
    cl=[x|(1<<i) for i,x in enumerate(H)]
    best=None
    for S in comb(range(n),4):
        if reduce(or_,(cl[i] for i in S))!=named or not biclique(H,S): continue
        opts=t&~reduce(or_,(cols(n)[i] for i in S))
        key=(opts.bit_count(),S,opts)
        if best is None or key<best: best=key
    return best
ss=list(seeds())
assert (len(ss),sum(row[2] for row in ss))==(135,526)
rows=[]
summary=defaultdict(Counter)
small=[]
for s,p,w,H in ss:
    t=types(H)
    T,h=game(H,t,not rows)
    cc,ix=triples(10)
    r=T[ix[B]]
    b=hardest4(H,t)
    rows.append((s,p,H,t,T,h,b))
    d=summary[s]
    d["seeds"]+=1
    d["B"]+=bool(r)
    d["every"]+=all(T)
    d["named"]+=(r&1023).bit_count()
    d["fresh"]+=(r>>10).bit_count()
    d["forced4"]+=bool(b is not None and b[0]==0)
    if all(T) and (b is None or b[0]):
        small.append((s,p,r.bit_count(),min((x.bit_count(),C) for x,C in zip(T,cc)),None if b is None else b[:2]))
print("shore : seeds, surviving B openings, all openings surviving, B-named, B-fresh, forced dominating four")
for s,d in sorted(summary.items()):
    print(s,*(d[k] for k in ("seeds","B","every","named","fresh","forced4")))
print("fixed-point iterations:",sorted(Counter(len(h)-1 for *_,h,b in rows).items()))
print("survive both:",len(small),"examples (s,p,#B,min opening,hardest4):",small[:10],"seconds:",round(monotonic()-start,2),flush=True)

# Branch on all three requirements with the same root. Each reply, old
# or new, must remain winning after every subsequent vertex is named.
nodes=Counter()
roots=Counter()
examples=[]
def explore(H,t,T,req,remaining,limit):
    if monotonic()-start>252 or limit[0]<=0:
        nodes["cutoff"]+=1
        return "?"
    limit[0]-=1
    n=len(H)
    ix=triples(n)[1]
    for C,r in req:
        if not (T[ix[C]]&(1<<r)):
            nodes["fixed_point_close"]+=1
            return "-"
    if not remaining:
        nodes["consistent_three_replies"]+=1
        if len(examples)<4: examples.append((s,p,tuple(H[i]&((1<<i)-1) for i in range(10,n)),req))
        return "+"
    r=req[0][1]
    N=H[r]|(1<<r)|((t&cols(n)[r])<<n)
    _,D,opts=min(((T[ix[C]]&N).bit_count(),C,T[ix[C]]&N) for C in remaining)
    rest=tuple(C for C in remaining if C!=D)
    unknown=False
    for opt in bits(opts):
        if opt<n:
            result=explore(H,t,T,req+((D,opt),),rest,limit)
        else:
            if limit[0]<=0 or monotonic()-start>252:
                nodes["cutoff"]+=1
                return "?"
            J=add(H,opt-n)
            u=types(J,t)
            b=hardest4(J,u)
            if b is not None and not b[0]:
                nodes["dom4_close"]+=1
                continue
            F,_=game(J,u)
            result=explore(J,u,F,req+((D,n),),rest,limit)
        if result=="+": return "+"
        if result=="?": unknown=True
    return "?" if unknown else "-"
switches=tuple((0,1,j) for j in B)
for s,p,H,t,T,h,b in rows:
    if monotonic()-start>252: break
    if not all(T) or (b is not None and not b[0]): continue
    rset=T[triples(10)[1][B]]
    for opt in bits(rset):
        if monotonic()-start>252: break
        if opt<10:
            J,u,r,F=H,t,opt,T
        else:
            J,u,r=add(H,opt-10),None,10
            u=types(J,t)
            b=hardest4(J,u)
            if b is not None and not b[0]:
                roots["-"]+=1
                continue
            F,_=game(J,u)
        roots[explore(J,u,F,((B,r),),switches,[48])]+=1
print("three-reply branching: root results (- closed,+ consistent local witnesses only,? cutoff)",dict(roots))
print("nodes",dict(nodes),"of",sum(v[2] for v in small),"eligible starts")
print("examples (shore/private, preceding-neighbor masks for vertices >=10, required states):",examples)
print("elapsed:",round(monotonic()-start,2),flush=True)
```
