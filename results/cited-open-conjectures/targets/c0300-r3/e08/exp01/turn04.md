```python
import base64, itertools as it, json, time, warnings, zlib
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

warnings.filterwarnings("ignore",message="The hashes produced")
start=time.monotonic()
class Budget(Exception): pass
def tick():
    if time.monotonic()-start>257: raise Budget
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m^=b
def graph(a):
    g=nx.empty_graph(len(a))
    g.add_edges_from((i,j) for i,s in enumerate(a) for j in bits(s) if i<j)
    return g
def adj(g):
    return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))
def encode(a):
    return nx.to_graph6_bytes(graph(a),header=False).strip().decode()
def snap(data):
    return base64.b85encode(zlib.compress(json.dumps(data).encode(),9)).decode()
def lo(n): return (3*n+7)//8

@lru_cache(maxsize=16384)
def info(a):
    n=len(a)
    @lru_cache(None)
    def f(s):
        if not s: return 0
        v=min(bits(s),key=lambda j:(a[j]&s).bit_count())
        N=s&a[v]; t=s^(1<<v)
        take=1+f(t&~N)
        if N.bit_count()<=1: return take
        if N.bit_count()==2:
            x,y=bits(N)
            return max(take,2+f(t&~(N|a[x]|a[y]))) if not a[x]&(1<<y) else take
        return max(take,f(t))
    return f

# A residual component cannot be cubic: it would have no edge to the removed star.
# Enumerate connected, NONCUBIC graphs of exact order and independence number.
@lru_cache(None)
def parts(m,k,cap,first=1):
    if not m:
        return ((),) if not k else ()
    if cap==0 or k<lo(m) or k>m: return ()
    out=[]
    for h in range(first,m+1):
        for l in range(lo(h),min(h,k-lo(m-h))+1):
            for rest in parts(m-h,k-l,cap-1,h):
                if rest and (h,l)>rest[0]: continue
                out.append(((h,l),)+rest)
    return tuple(out)

def assemblies(types):
    groups=[(key,len(list(gr))) for key,gr in it.groupby(types)]
    lists=[]
    for (h,k),cnt in groups:
        gs=gen(h,k)
        if not gs: return
        lists.append(it.combinations_with_replacement(gs,cnt))
    for combo in it.product(*lists):
        a=[]; blocks=[]
        for group in combo:
            for b in group:
                L=len(a); blocks.append(((1<<len(b))-1)<<L)
                a.extend(s<<L for s in b)
        yield tuple(a),blocks

done={}; profile=Counter()
@lru_cache(None)
def gen(n,k):
    tick()
    if n==1: return ((0,),) if k==1 else ()
    if n<1 or k<lo(n) or k>n: return ()
    found=[]; bins=defaultdict(list); seen=set()
    for d in (1,2):
        m=n-d-1
        if m<0: continue
        for kr in range(max(0,k-d,lo(m)),k):
            for types in parts(m,kr,2*d):
                for a,blocks in assemblies(types):
                    tick()
                    ports=[i for i,s in enumerate(a) if s.bit_count()<3]
                    need1=sum(1<<i for i in ports if a[i].bit_count()<d)
                    need2=sum(1<<i for i in ports if a[i].bit_count()+1<d)
                    cap1=sum(1<<i for i in ports if a[i].bit_count()==2)
                    if need1.bit_count()+need2.bit_count()>2*d: continue
                    opts=([0] if d==1 else [])+[1<<i for i in ports]
                    opts.extend((1<<i)|(1<<j) for i,j in it.combinations(ports,2) if not a[i]>>j&1)
                    allv=(1<<m)-1
                    for Ns in (it.combinations_with_replacement(opts,2) if d==2 else ((s,) for s in opts)):
                        U=Ns[0]; D=0
                        if d==2:
                            D=U&Ns[1]; U|=Ns[1]
                        if D&cap1 or need1&~U or need2&~D or any(not U&B for B in blocks): continue
                        if d==2 and max(1+kr,2+info(a)(allv&~U))!=k: continue
                        b=list(a)+[N|(1<<(n-1)) for N in Ns]+[((1<<d)-1)<<m]
                        for i,N in enumerate(Ns):
                            for j in bits(N): b[j]|=1<<(m+i)
                        b=tuple(b)
                        if b in seen: continue
                        seen.add(b)
                        # Canonical choice among minimum-degree vertices, using only
                        # neighbor degrees. At least one representative survives.
                        sig=lambda v:tuple(sorted(b[j].bit_count() for j in bits(b[v])))
                        sv=sig(n-1)
                        if any(s.bit_count()==d and sig(i)<sv for i,s in enumerate(b)): continue
                        g=graph(b)
                        key=(sum(map(int.bit_count,b)),nx.weisfeiler_lehman_graph_hash(g,iterations=4))
                        if any(nx.is_isomorphic(g,h) for h in bins[key]): continue
                        if not nx.check_planarity(g)[0]: continue
                        bins[key].append(g); found.append(b)
    done[n,k]=len(found)
    if len(found)>150 or (n%8==0 and 8*k==3*n) or time.monotonic()-start>150:
        print("completed subproblem",n,k,len(found),"secs",round(time.monotonic()-start,1),flush=True)
    return tuple(found)

cat={}
try:
    for n in (8,16,24,32):
        gs=list(gen(n,3*n//8))
        if n>8:
            h=n//2
            g=nx.Graph()
            for i in range(h):
                g.add_edges_from(((i,(i+1)%h),(i,i+h),(i+h,h+(i+2)%h)))
            a=adj(g)
            assert all(x.bit_count()==3 for x in a) and info(a)((1<<n)-1)==3*n//8
            gs.append(a)
        assert all(info(a)((1<<n)-1)==3*n//8 for a in gs)
        cat[n]=[encode(a) for a in gs]
        print("ORDER",n,len(gs),"by edges",dict(sorted(Counter(sum(map(int.bit_count,a))//2 for a in gs).items())),
              "CAT",snap(cat),flush=True)
except Budget:
    print("BUDGET. Largest completed subproblems",sorted(done.items(),reverse=True)[:30],flush=True)
```
