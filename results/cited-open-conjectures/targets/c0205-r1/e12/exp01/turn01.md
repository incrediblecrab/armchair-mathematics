```python
import os, tempfile, json, gzip, hashlib, math
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, groupby, product
import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

work = tempfile.mkdtemp(prefix="heavy15_", dir=".")
print("workspace", work, flush=True)

# Exact interior feasibility, with the three matched endpoints and exceptional
# vertex existentially quantified. The total flow forces their exact counts.
flow_source = '''
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

def feasible(side, deg, allowed):
    n = len(deg)
    F = 3*n-3
    lo = [max(0,4-d) for d in deg]
    hi = [4+(side=="X")-d for d in deg]
    if any(h<l for h,l in zip(hi,lo)) or not sum(lo)<=F<=sum(hi):
        return False
    if any(m.bit_count()<l for m,l in zip(allowed,lo)):
        return False
    if any(sum((m>>j)&1 for m in allowed)<2 for j in range(n)):
        return False
    s,t,a,b = range(2*n,2*n+4)
    cap = np.zeros((b+1,b+1),dtype=np.int32)
    bal = [0]*(b+1)
    def edge(i,j,l,h):
        cap[i,j]=h-l
        bal[i]-=l
        bal[j]+=l
    for i,(l,h) in enumerate(zip(lo,hi)):
        edge(s,i,l,h)
        for j in range(n):
            if (allowed[i]>>j)&1:
                cap[i,n+j]=1
    for j in range(n):
        edge(n+j,t,2,3)
    edge(t,s,F,F)
    need=0
    for i,v in enumerate(bal):
        if v>0:
            cap[a,i]=v
            need+=v
        elif v<0:
            cap[i,b]=-v
    return int(maximum_flow(csr_matrix(cap),a,b).flow_value)==need
'''
with open(os.path.join(work,"interior.py"),"x") as f:
    f.write(flow_source)
exec(flow_source)

# A colored tree key is the least rooted, recursively sorted encoding over
# all roots. Root multiplicity times rooted stabilizer gives its group order.
trees = defaultdict(dict)
for n in range(1,13):
    gs = [nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)
    for g in gs:
        col = nx.bipartite.color(g)
        for flip in range(2):
            def enc(v,p):
                return (col[v]^flip,tuple(sorted(enc(w,v) for w in g[v] if w!=p)))
            roots = [enc(v,None) for v in g]
            key = min(roots)
            if key in trees[n]:
                continue
            def stabilizer(k):
                ch=k[1]
                return (math.prod(stabilizer(w) for w in ch) *
                        math.prod(math.factorial(m) for m in Counter(ch).values()))
            ny = sum((c^flip)==0 for c in col.values())
            leaves = sum(d==1 for _,d in g.degree())
            trees[n][key]=(ny,roots.count(key)*stabilizer(key),n==1 or n-1+leaves<=10)

def partitions(rem,k,low=1):
    if k==1:
        if rem>=low:
            yield (rem,)
        return
    for a in range(low,rem//k+1):
        for p in partitions(rem-a,k-1,a):
            yield (a,)+p

@lru_cache(None)
def single(side, inside, outside, b):
    # For one cut only the degree multiset of U, B and their complement
    # matters. Simultaneously permuting rows and columns preserves the diagonal.
    n=len(inside)+len(outside)
    u=len(inside)
    b=min(b,len(outside))
    if any(4-d>u+b-1 for d in inside):
        return False
    if n>u+b and n-u-1<2:
        return False
    seen=set()
    for inds in combinations(range(len(outside)),b):
        bv=tuple(outside[i] for i in inds)
        if bv in seen:
            continue
        seen.add(bv)
        rest=tuple(outside[i] for i in range(len(outside)) if i not in inds)
        deg=inside+bv+rest
        allowed=[((1<<(u+b if i<u else n))-1) & ~(1<<i) for i in range(n)]
        if feasible(side,deg,allowed):
            return True
    return False

@lru_cache(None)
def subsets(n):
    return [tuple(i for i in range(n) if (s>>i)&1) for s in range(1<<n)]

def support(side, rows, edgeids):
    n=len(rows)
    full=(1<<n)-1
    subsets_n=subsets(n)
    deg=[r.bit_count() for r in rows]
    hits=[0]*(1<<n)
    twice=hits.copy()
    result=0
    for u in range(1,1<<n):
        bit=u&-u
        i=bit.bit_length()-1
        v=u^bit
        hits[u]=hits[v]|rows[i]
        twice[u]=twice[v]|(hits[v]&rows[i])
        uniq=hits[u]^twice[u]
        b=3-hits[u].bit_count()
        if b<0 or not uniq:
            continue
        em=0
        for i in subsets_n[u]:
            for j,e in edgeids[i]:
                if (uniq>>j)&1:
                    em|=1<<e
        if not (em & ~result):
            continue
        di=tuple(sorted(deg[i] for i in subsets_n[u]))
        do=tuple(sorted(deg[i] for i in subsets_n[full^u]))
        if single(side,di,do,b):
            result |= em
    return result

cnt=Counter()
weighted=Counter()
hist=Counter()
parts=defaultdict(Counter)
digest=hashlib.sha256()
fact=math.factorial(8)*math.factorial(7)
with gzip.open(os.path.join(work,"orbits.jsonl.gz"),"wt") as out:
    for p in partitions(15,4):
        choices=[]
        for n,grp in groupby(p):
            k=len(list(grp))
            choices.append(combinations_with_replacement(sorted(trees[n]),k))
        for groups in product(*choices):
            keys=sum(groups,())
            info=[trees[n][key] for n,key in zip(p,keys)]
            if sum(v[0] for v in info)!=8:
                continue
            aut=math.prod(v[1] for v in info)*math.prod(math.factorial(m) for m in Counter(keys).values())
            assert fact%aut==0
            wt=fact//aut
            def count(s):
                cnt[s]+=1
                weighted[s]+=wt
                parts[p][s]+=1
            count("all")
            charge=all(v[2] for v in info)
            if charge:
                count("component_charge")
            idx=[0,0]
            edges=[]
            def number(k):
                c,ch=k
                i=idx[c]
                idx[c]+=1
                for w in ch:
                    j=number(w)
                    edges.append((i,j) if c==0 else (j,i))
                return i
            for key in keys:
                number(key)
            assert idx==[8,7] and len(edges)==11
            edges.sort()
            rows=[0]*8
            rev=[0]*7
            ey=[[] for _ in rows]
            ex=[[] for _ in rev]
            for e,(i,j) in enumerate(edges):
                rows[i]|=1<<j
                rev[j]|=1<<i
                ey[i].append((j,e))
                ex[j].append((i,e))
            dx=[r.bit_count() for r in rev]
            degree_ok=(max(r.bit_count() for r in rows)<=4 and max(dx)<=5 and dx.count(5)<=1)
            my=mx=-1
            if degree_ok:
                count("degree")
                if charge:
                    count("degree_charge")
                my=support("Y",rows,ey)
                mx=support("X",rev,ex)
                h=(my|mx).bit_count()
                hist[charge,h]+=1
                if h==11:
                    count("unary_survivor")
                    if charge:
                        count("unary_survivor_charge")
            rec=[list(p),rows,wt,int(charge),my,mx]
            line=json.dumps(rec,separators=(",",":"))+"\n"
            out.write(line)
            digest.update(line.encode())
print("orbits",dict(cnt))
print("labelled",dict(weighted))
print("single-witness union sizes, (component-charge-pass, size):",sorted(hist.items()))
print("partition: all, degree, degree+charge, unary-survivor, unary-survivor+charge")
for p,c in sorted(parts.items()):
    print(p,*(c[s] for s in ("all","degree","degree_charge","unary_survivor","unary_survivor_charge")))
print("degree-multiset cache",single.cache_info())
print("orbit manifest sha256",digest.hexdigest())
```
