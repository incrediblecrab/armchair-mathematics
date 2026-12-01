```python
import itertools as it, math, time, collections
from functools import lru_cache
import networkx as nx
import sympy as sp

def simple3(t, prev):
    # A line is recorded only when it has at least three points.
    # prev also includes the rank-two geometry with all old points collinear.
    bags=collections.defaultdict(list); result=[]
    z=1<<(t-1)
    for old in prev:
        lines=list(old)+[a|b for a,b in it.combinations([1<<i for i in range(t-1)],2)
                         if not any((a|b)&l==(a|b) for l in old)]
        def gen(j,used,chosen):
            L=tuple(sorted((set(old)-set(chosen))|{x|z for x in chosen}))
            G=nx.Graph()
            for i in range(t):G.add_node(i,kind="p")
            for h,l in enumerate(L):
                G.add_node(t+h,kind="l")
                G.add_edges_from((i,t+h) for i in range(t) if l>>i&1)
            key=tuple(sorted(tuple(sorted(l.bit_count() for l in L if l>>i&1)) for i in range(t)))
            if not any(nx.is_isomorphic(G,H,node_match=lambda a,b:a["kind"]==b["kind"]) for H in bags[key]):
                bags[key].append(G); result.append(L)
            for i in range(j,len(lines)):
                if not lines[i]&used:gen(i+1,used|lines[i],chosen+(lines[i],))
        gen(0,0,())
    return result

def comps(n,t):
    if not t:
        if n==0:yield ()
        return
    for p in it.combinations(range(1,n),t-1):
        a=(0,)+p+(n,);yield tuple(v-u for u,v in zip(a,a[1:]))

@lru_cache(None)
def kernel(d,last):
    return [(-1)**(1+d+i)*math.comb(d-last-i,i) for i in range((d-last)//2+1)]

def dualgamma(n,mult,L,k):
    blocks=[]
    for j in mult:blocks.extend([1<<len(set(blocks))]*j)
    blocks+=([0]*(n-len(blocks)))
    N=1<<n
    support=[0]*N
    for i in range(1,N):
        x=i&-i;support[i]=support[i-x]|blocks[x.bit_length()-1]
    rr={s:min(s.bit_count(),k) for s in set(support)}
    if k==3:
        for s in rr:
            if rr[s]==3 and any(s&l==s for l in L):rr[s]=2
    ranks=[i.bit_count()-k+rr[support[N-1-i]] for i in range(N)]
    F={}
    for i,r in enumerate(ranks):
        comp=N-1-i;v=comp
        while v:
            a=v&-v
            if ranks[i|a]==r:break
            v-=a
        if v:continue
        if r==0:F[i]=[1];continue
        last=i==N-1
        g=[0]*((r-last)//2+1);j=i
        while j:
            j=(j-1)&i
            if j not in F:continue
            u=kernel(r-ranks[j],last)
            for h,y in enumerate(u):
                for b,w in enumerate(F[j]):g[h+b]+=y*w
        F[i]=g
    return tuple(F[N-1])

@lru_cache(None)
def good(g):
    x=sp.Symbol("x");P=sp.Poly.from_list(list(reversed(g)),x)
    return all(a>0 for a in g) and sum(m*f.count_roots(-sp.oo,0) for f,m in P.sqf_list()[1])==P.degree()

st=time.monotonic(); classes={2:[()]}; 
for t in range(3,10):
    classes[t]=simple3(t,classes[t-1])
    print("simple rank-three types",t,len(classes[t])-1,flush=True)
cases=collections.Counter();polys=collections.defaultdict(set)
for n in [8,9]:
    for k in range(4):
        for t in (range(k,n+1) if k>=2 else [k]):
            ls=[()] if k<=2 else [L for L in classes[t] if (1<<t)-1 not in L]
            for L in ls:
                for z in range(t,n+1):
                    for mult in comps(z,t):
                        g=dualgamma(n,mult,L,k);cases[n,k]+=1;polys[n,k].add(g)
                        if not good(g):
                            print("failure",n,k,mult,L,g,flush=True);raise SystemExit
        print("n,dual rank,cases,distinct gamma polynomials",n,k,cases[n,k],len(polys[n,k]),flush=True)
print("elapsed",time.monotonic()-st)
```
