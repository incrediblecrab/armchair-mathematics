```python
from itertools import product
from functools import lru_cache
from collections import defaultdict
from time import monotonic

# Seek an all-words certificate, not just witnesses for individual short words.
# A failing lower bound below is inconclusive, never an UNSAT certificate.
H,A,B,C,D,X=range(6)
def edge(a,b): return tuple(sorted((a,b)))
def cyc(p): return {edge(p[i-1],p[i]) for i in range(len(p))}
def tri(p):
    if len(p)<=3: return [frozenset()]
    return sorted({frozenset((a|b|{edge(p[0],p[i]),edge(p[i],p[-1])})-cyc(p))
                   for i in range(1,len(p)-1) for a in tri(p[:i+1]) for b in tri(p[i:])},
                  key=lambda z:sorted(z))
E={}; N={}; split={}; R={}; L={}; masks={}
def tile(t,e,s=None):
    E[t]=e; split[t]=s
    nb=N[t]={i:{b if a==i else a for a,b in e if i in (a,b)}
             for i in set().union(*map(set,e))}
    vs=sorted(nb)
    rows=defaultdict(set)
    for cc in product(range(4),repeat=len(vs)-1):
        col=dict(zip(vs,(0,)+cc))
        m={i:sum({1<<col[j] for j in v}) for i,v in nb.items()}
        if any(m[i].bit_count()<min(3,len(nb[i])) for i in vs if i>=5): continue
        def side(z): return (col.get(z,-1),col.get(z+1,-1),m.get(z,0),m.get(z+1,0))
        rows[side(A)].add((side(C),m[H]>>1))
    R[t]=sorted({r for rr in rows.values() for r,h in rr})
    ri={r:i for i,r in enumerate(R[t])}
    L[t]={}
    for l,rr in rows.items():
        a=[0]*8
        for r,h in rr:
            b=1<<ri[r]
            for k in range(8):
                if h&k==k: a[k]|=b
        L[t][l]=a
    return t
core=cyc((H,A,C))
I=[tile('G',core),tile('E',core|cyc((A,C,X))),
   tile('TL',core|cyc((A,C,B))),tile('TR',core|cyc((A,C,D)))]
q=(A,C,D,B)
I += [tile(f'Q{i}0',core|cyc(q)|di) for i,di in
      enumerate(tri(q)+[frozenset(edge(v,X) for v in q)])]
S=[]
for l,r in product(range(2),repeat=2):
    q=(H,)+((B,) if l else ())+(A,C)+((D,) if r else ())
    for i,di in enumerate(tri(q)): S.append(tile(f'S{l}{r}{i}',cyc(q)|di,(l,r)))
@lru_cache(None)
def legal(u,v):
    return split[u] is None or (split[u][1]==split[v][0] and not
           (split[u][1] and edge(H,C) in E[u] and edge(H,A) in E[v]))
@lru_cache(None)
def matrix(u,v):
    ks=[]
    for x in (A,B):
        a,b=N[u].get(x+2,set()),N[v].get(x,set())
        ks.append(min(3,len(a)+len(b)-int(H in a and H in b)-int(5-x in a and 3-x in b)))
    rows=[]
    for r in R[u]:
        a=[0]*8
        for l,vec in L[v].items():
            if all((min(r[x],l[x])<0 or r[x]==l[x]) and
                   (r[x+2]|l[x+2]).bit_count()>=ks[x] for x in (0,1)):
                for k in range(8): a[k]|=vec[k]
        rows.append(a)
    return rows
@lru_cache(maxsize=180000)
def chunk(u,v,k,off,b):
    if not b: return 0
    bit=b&-b
    return matrix(u,v)[off+bit.bit_length()-1][k]|chunk(u,v,k,off,b^bit)
@lru_cache(maxsize=100000)
def image(u,v,k,bits):
    ans=off=0
    while bits:
        if bits&255: ans|=chunk(u,v,k,off,bits&255)
        off+=8;bits>>=8
    return ans
subs=[tuple(k for k in range(8) if k&j==k) for j in range(8)]
@lru_cache(maxsize=50000)
def step(u,v,vec):
    res=[]
    for j in range(8):
        ans=0
        for k in subs[j]:
            if vec[k]: ans|=image(u,v,j^k,vec[k])
        res.append(ans)
    return tuple(res)

def dominate(s,r):
    return s[:2]==r[:2] and all((s[i]&r[i])==r[i] for i in (2,3))
def seeds(alpha,u):
    inc=[v for v in alpha if legal(v,u)]
    out=[v for v in alpha if legal(u,v)]
    cand=[]
    for i,r in enumerate(R[u]):
        cols=[]
        for c in r[:2]:
            if c>0 and c not in cols: cols.append(c)
        if cols!=list(range(1,1+len(cols))): continue
        dom=sum(1<<j for j,s in enumerate(R[u]) if dominate(s,r))
        f=min(matrix(u,v)[i][0].bit_count()/len(R[v]) for v in out)
        b=min(sum(bool(z[0]&dom) for z in matrix(v,u))/len(R[v]) for v in inc)
        cand.append((min(f,b),f*b,dom.bit_count(),i,dom))
    return sorted(cand,reverse=True)

def universal(alpha,u,i,dom,mem,deadline):
    # For each suffix, intersect (never union) over different words. Thus every
    # surviving signature has an actual realizing path for EVERY such word.
    dp={(u,):(1<<i,0,0,0,0,0,0,0)}
    seen={}; hits=[]; n=0
    while n<=38 and monotonic()<deadline:
        state=frozenset(dp.items())
        if state in seen: return hits,(seen[state],n-seen[state])
        seen[state]=n
        end=[val[7] for tail,val in dp.items() if tail[-1]==u]
        if end and all(b&dom for b in end): hits.append(n)
        nd={}
        for tail,vec in dp.items():
            a=tail[-1]
            for v in alpha:
                if not legal(a,v): continue
                key=(tail+(v,))[-mem:]
                val=step(a,v,vec)
                if key in nd:
                    nd[key]=tuple(x&y for x,y in zip(nd[key],val))
                else: nd[key]=val
        dp=nd;n+=1
    return hits,None

for name,alpha0 in [('interrupted',I),('spoke',S)]:
    deadline=monotonic()+112
    active=list(alpha0)
    # When all large cycles containing an anchor are certified, remove that
    # letter for subsequent anchor searches. Small exceptions remain explicit.
    for u in alpha0:
        if monotonic()>deadline: break
        if len(active)==1 and u in ('G','S000'): continue
        cand=seeds(active,u)
        best=(0,None)
        for mem,limit in ((1,4),(2,5),(3,2)):
            for _,__,___,i,dom in cand[:limit]:
                if monotonic()>deadline: break
                hits,rep=universal(tuple(active),u,i,dom,mem,deadline)
                rec=(R[u][i],mem,hits,rep)
                if rep:
                    a,p=rep
                    if all(j in hits for j in range(a,a+p)):
                        first=next(j for j in range(a+1) if all(k in hits for k in range(j,a)))
                        best=(1000,('ALL FROM',first,'extra', [j for j in hits if j<first],
                                    'seed/memory/repeat',R[u][i],mem,rep))
                        break
                if len(hits)>best[0]: best=(len(hits),rec)
            if best[0]==1000:break
        print(name,'alphabet size',len(active),'anchor',u,'result',best,flush=True)
        if best[0]==1000: active.remove(u)
    print(name,'letters remaining if large',active,flush=True)
```
