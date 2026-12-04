```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd

@lru_cache(None)
def size(R):
    return 1 + sum(map(size,R))

def graph(R):
    adj = []
    def visit(t,parent):
        v = len(adj)
        adj.append([])
        if parent >= 0:
            adj[parent].append(v)
            adj[v].append(parent)
        for u in t:
            visit(u,v)
    visit(R,-1)
    return adj

@lru_cache(None)
def shape(R):
    A = graph(R)
    hubs = [i for i,v in enumerate(A) if len(v)==3]
    if not hubs:
        return ("P",len(A))
    sides = []
    for h in hubs:
        arms = []
        for v in A[h]:
            u,l = h,1
            while len(A[v])==2:
                u,v = v,next(w for w in A[v] if w!=u)
                l += 1
            if len(A[v])==1:
                arms.append(l)
            else:
                d = l
        sides.append(tuple(sorted(arms)))
    if len(hubs)==1:
        return ("Y",*sides[0])
    return ("B",*sorted(sides),d)

def mul(A,B,lim):
    C = [Counter() for _ in range(lim+1)]
    for i,ai in enumerate(A):
        for j in range(min(lim-i,len(B)-1)+1):
            for f,m in ai.items():
                for g,t in B[j].items():
                    C[i+j][tuple(sorted(f+g))] += m*t
    return C

@lru_cache(None)
def trims(R,lim):
    C = [{():1}]
    for u in R:
        C = mul(C,trims(u,min(size(u),lim)),lim)
    if size(R)<=lim:
        while len(C)<=size(R):
            C.append(Counter())
        C[size(R)][(shape(R),)] = 1
    return C

def path(a):
    t = ()
    for _ in range(a-1):
        t = (t,)
    return t

def profile(T,n):
    a,b,c,e,d = T
    r = tuple(sorted((path(c),path(e))))
    for _ in range(d-1):
        r = (r,)
    A = graph(tuple(sorted((path(a),path(b),r))))
    def rooted(v,u):
        return tuple(sorted(rooted(w,v) for w in A[v] if w!=u))
    v,u = 0,-1
    while True:
        t = next((w for w in A[v] if w!=u and 2*size(rooted(w,v))>n),None)
        if t is None: break
        u,v = v,t
    R = rooted(v,-1)
    return [tuple(sorted(f.items())) for f in trims(R,(n-1)//2)]

def tuples(n):
    for l in range(3,n//2+1):
        for r in range(l,n-l+1):
            for a in range(1,(l-1)//2+1):
                for c in range(a if l==r else 1,(r-1)//2+1):
                    yield a,l-1-a,c,r-1-c,n-l-r+1

def form(f,s):
    if len(f)==1 and f[0][0]=="P":
        return "P"
    if len(f)==2 and f==(("P",1),("P",s-1)):
        return "P1*Pprev"
    if len(f)==1 and f[0][0]=="Y":
        return "Y(1,..)" if 1 in f[0][1:] else "Y"
    return str(f)

freq, examples = Counter(),{}
ncancel = nleft = 0
for n in range(6,33):
    Ts = list(tuples(n))
    prof = [profile(T,n) for T in Ts]
    groups = [list(range(len(Ts)))]
    for s in range(1,(n-1)//2+1):
        live = []
        for g in groups:
            bs = defaultdict(list)
            for i in g: bs[prof[i][s]].append(i)
            live.extend(v for v in bs.values() if len(v)>1)
            for (p,I),(q,J) in combinations(bs.items(),2):
                v = Counter(dict(p))
                v.subtract(dict(q))
                terms = sorted((f,z) for f,z in v.items() if z)
                div = 0
                for _,z in terms: div = gcd(div,z)
                if terms[0][1]<0: div = -div
                pattern = tuple(sorted((form(f,s),z//div) for f,z in terms))
                neg = tuple(sorted((nm,-z) for nm,z in pattern))
                pattern = min(pattern,neg)
                freq[pattern] += len(I)*len(J)
                if pattern not in examples:
                    examples[pattern] = (n,s,Ts[I[0]],Ts[J[0]],terms)
        groups = live
    nleft += sum(len(g)*(len(g)-1)//2 for g in groups)
print("First formal complement-profile differences, by primitive pattern; tested n<=32")
for pat,count in freq.most_common(35):
    print(pat,count,examples[pat])
print("number of patterns:",len(freq),"pairs unresolved:",nleft)
```
