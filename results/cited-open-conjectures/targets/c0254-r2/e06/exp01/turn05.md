```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from time import monotonic

data = """2 010101 0
4 010203121323 0
4 010102132323 0,2
6 010203121425343545 0,2
6 010203141524253435 0
6 020304121315234545 0,2,6,7
6 010204131523234545 0,1,5
6 010104132323254545 0,2
8 010203121324354647565767 0,1,5
8 010203121425343647565767 0,1,2,5,6
8 010203121425363746475657 0,2,6
8 010203141524263536475767 0
8 010203141524263537475667 0,1
8 020306121417253435456767 0,1,2,6,7,8,10
8 010206121425343537456767 0,2,3,4,10
8 020306141517242534356767 0,2,6,10
8 030406121315232745456767 0,1,3,4,5,8
8 020306121315234545476767 0,2,6,7,9
8 020304121315263745456767 0,2,8
8 020304121315234546576767 0,2,6,7,8,10
8 020406131517232345456767 0,6
8 010406131523232745456767 0,1,2,5,7,8
8 010204131523263745456767 0,1,2,8
8 010106132323254545476767 0,2
10 010405121623273438495758686979 0"""

# Each template includes the decorated path vertex at its last index.
A = [(i,j) for i in range(3) for j in range(3,6) if (i,j)!=(0,3)] + [(0,6),(3,6)]
B = A + [(u+7,v+7) for u,v in A] + [(6,14),(13,14)]
templates = [[], A+[(6,7)], B+[(14,15)]]
sizes = [0,8,16]

def segment_options():
    tab = defaultdict(set)
    for a,b in product(range(2),repeat=2):
        tab[0,a,b].add((int(a==b),int(a==b),0))
    for k in (1,2):
        N = sizes[k]
        adj = [0]*N
        for u,v in templates[k]:
            adj[u] |= 1<<v
            adj[v] |= 1<<u
        for black in range(1<<N):
            x = (black>>(N-1))&1
            if any((adj[u] & (black if black>>u&1 else ~black)).bit_count()>1
                   for u in range(N-1)):
                continue
            h = (adj[-1] & (black if x else ~black)).bit_count()
            for a,b in product(range(2),repeat=2):
                lu,lv = int(a==x),int(b==x)
                if h+lu+lv<=1:
                    tab[k,a,b].add((lu,lv,black.bit_count()))
    return tab

local = segment_options()

def edge_order(E,root):
    inc = [sum(1<<j for j,e in enumerate(E) if u in e) for u in range(root+1)]
    inf = 10**12
    cost = [inf]*(1<<len(E))
    cost[0] = 0
    pred = [0]*len(cost)
    for S in range(1,len(cost)):
        P = S if S.bit_count()>1 else S&inc[root]
        best = inf
        while P:
            b = P&-P
            if cost[S^b]<best:
                best,pred[S] = cost[S^b],b
            P -= b
        if best<inf:
            cost[S] = best+(1<<sum(1+(u!=root) for u,h in enumerate(inc) if h&S and h&~S))
    S = len(cost)-1
    seq = []
    while S:
        b = pred[S]
        seq.append(b.bit_length()-1)
        S ^= b
    return seq[::-1]

def expand(n,E,digits):
    N,edges = n+1,[]
    for (u,v),k in zip(E,digits):
        if not k:
            edges.append((u,v))
        else:
            edges.extend((N+x,N+y) for x,y in templates[k])
            mid = N+sizes[k]-1
            edges.extend([(u,mid),(mid,v)])
            N += sizes[k]
    deg = Counter(w for e in edges for w in e)
    assert len(deg)==N and deg[n]==2 and all(deg[u]==3 for u in deg if u!=n)
    simple = len({tuple(sorted(e)) for e in edges})==len(edges)
    return N,simple

indexed = Counter()
tables = [Counter(),Counter()]
examples = {}
def test(n,s,r,E0):
    seq = edge_order(E0,n)
    E = [E0[j] for j in seq]
    m = len(E)
    place = [3**(m-1-i) for i in range(m)]
    ends = list(map(set,E))
    front = [sorted(set().union(*ends[:i]) & set().union(*ends[i:])) for i in range(m+1)]
    @lru_cache(None)
    def step(i, state):
        u,v = E[i]
        known = dict(zip(front[i],state))
        free = [w for w in (u,v) if w not in known]
        out = [set(),set(),set()]
        for vals in product(*[(2,) if w==n else (0,2) for w in free]):
            at = known | dict(zip(free,vals))
            newblack = sum(vals)//2
            for k in range(3):
                for lu,lv,nb in local[k,at[u]//2,at[v]//2]:
                    if (at[u]&1)+lu>1 or (at[v]&1)+lv>1:
                        continue
                    t = tuple(at[w]+(lu if w==u else lv if w==v else 0)
                              for w in front[i+1])
                    h = lu if u==n else lv if v==n else 0
                    bc = nb+newblack
                    dd = 2*bc-sizes[k]-len(free)
                    out[k].add((t,h,bc,dd))
        return out
    @lru_cache(None)
    def target(i,state,remaining,zero_load):
        if i==m:
            return int(remaining==0)
        z = 0
        for k,ops in enumerate(step(i,state)):
            b = 0
            for t,h,_,dd in ops:
                if not (zero_load and h):
                    b |= target(i+1,t,remaining-dd,zero_load)
            z |= b<<(k*place[i])
        return z
    M,F = target(0,(),1,False),target(0,(),-1,True)
    assert (M|F).bit_count()==3**m
    target.cache_clear()
    # Full spectrum on a fixed word: bit (512*root_load + black_count).
    @lru_cache(None)
    def spectrum(i,state,word):
        if i==m:
            return 1
        k,w = divmod(word,place[i])
        z = 0
        for t,h,bc,_ in step(i,state)[k]:
            z |= spectrum(i+1,t,w)<<(512*h+bc)
        return z
    for name,bits in [('M only',M&~F),('F only',F&~M)]:
        # Iterate sparse set bits without repeated full-width bigint shifts.
        for byte_index,byte in enumerate(bits.to_bytes((bits.bit_length()+7)//8,'little')):
            while byte:
                b = byte&-byte
                word = 8*byte_index+b.bit_length()-1
                byte ^= b
                digits = [(word//p)%3 for p in place]
                original = [0]*m
                for j,k in zip(seq,digits):
                    original[j] = k
                N,simple = expand(n,E0,original)
                z = spectrum(0,(),word)
                assert N<512 and z>>1024==0
                table = tuple(tuple(2*i-N for i in range(N+1) if z>>(512*h+i)&1)
                              for h in (0,1))
                assert ((1 in table[0] or 1 in table[1]),-1 in table[0]) == (
                    name=='M only',name=='F only')
                indexed[name,simple] += 1
                tables[0][table] += 1
                if simple:
                    tables[1][table] += 1
                    rep = (N,n,s,r,''.join('.AB'[k] for k in original))
                    examples[table] = min(rep,examples.get(table,rep))
    step.cache_clear()
    spectrum.cache_clear()

start = monotonic()
for line in data.splitlines():
    sn,s,reps = line.split()
    n = int(sn)
    kernel = [(int(s[i]),int(s[i+1])) for i in range(0,len(s),2)]
    for r in map(int,reps.split(',')):
        u,v = kernel[r]
        test(n,s,r,kernel[:r]+[(u,n)]+kernel[r+1:]+[(v,n)])
print("one-sided indexed expansions by (state,simple)",dict(indexed))
assert sum(indexed.values())==6092
print("distinct full tables: all / simple",*[len(t) for t in tables])
for t,rep in sorted(examples.items()):
    print("simple full table",t,"indexed multiplicity",tables[1][t],"smallest representative",rep)
print("classification seconds",round(monotonic()-start,2),flush=True)

def bridge(t,u):
    ds = {a+sign*b for i in (0,1) for a in t[i] for j in (0,1) for b in u[j]
          for sign in (-1,1) if sign<0 or (i==0 and j==0)}
    return ds | {-d for d in ds}

def hub(ts):
    states = {(0,1)}
    for t in ts:
        states = {(load+(sign==1),d+sign*b) for load,d in states
                  for h in (0,1) for b in t[h] for sign in (-1,1)
                  if sign<0 or (load==0 and h==0)}
    ds = {d for _,d in states}
    return ds | {-d for d in ds}

for which,t in zip(("all reduced","simple expanded"),tables):
    for k in (2,3):
        patterns = Counter()
        for ts in combinations_with_replacement(t,k):
            ds = bridge(*ts) if k==2 else hub(ts)
            patterns[0 in ds,2 in ds] += 1
        print(which,"bridge" if k==2 else "hub","distinct table tuples by (D=0,D=2)",
              dict(patterns))
        assert not patterns[False,False]
```
