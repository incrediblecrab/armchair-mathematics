```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
import time

# Can an arbitrarily long complementary arc in a forcing-sector ring be
# replaced by a short one? Keep the JOINT supplies to all five ports,
# not independent possibilities for individual port vertices.
start=time.monotonic()
bases=[tuple(tuple(map(int,f)) for f in w.split()) for w in
       ("065 076 017 167 126 236 346 486 458 568",
        "065 076 017 167 126 286 258 235 345 568")]
def adj(F):
    return [set(w for f in F if v in f for w in f if v!=w) for v in range(1+max(map(max,F)))]
def union(xs):
    a=0
    for x in xs: a|=x
    return a
def pareto(xs):
    out=[]
    for x in sorted(set(xs),key=lambda x:(-x.bit_count(),x)):
        if not any(x&y==x for y in out): out.append(x)
    return tuple(sorted(out))
def canon(d):
    return tuple((key,pareto(xs)) for key,xs in sorted(d.items()) if xs)
def records(F,ports,normalize):
    N=adj(F); z=[-1]*len(N); z[0]=0
    l,x,r,y=ports
    if normalize: z[l]=1
    order=sorted((v for v in range(len(N)) if z[v]<0),key=lambda v:-len(N[v]))
    d=defaultdict(set)
    def rec(j):
        if j==len(order):
            s=[union(1<<z[w] for w in ns) for ns in N]
            if any(s[v].bit_count()<min(3,len(N[v])) for v in range(len(N)) if v not in (0,l,x,r,y)): return
            if normalize and z[x] not in (0,2): return
            # 5 nibbles: left m,x; right m,x; hub.
            val=sum(s[v]<<(4*i) for i,v in enumerate((l,x,r,y,0)))
            d[z[l],z[x],z[r],z[y]].add(val)
            return
        v=order[j]
        for c in set(range(4))-{z[w] for w in N[v]}:
            z[v]=c; rec(j+1); z[v]=-1
    rec(0)
    return canon(d)
ports=[(1,2,5,4),(5,4,1,2)]
units=[records(D,p,False) for D in bases for p in ports]
initial=[tuple((key,vals) for key,vals in tab if key[0]==1 and key[1] in (0,2)) for tab in units]
lookup=[]
for U in units:
    by=defaultdict(list)
    for (m,x,r,y),vals in U:
        for v in vals: by[m,x].append((r,y,v))
    lookup.append(by)

@lru_cache(None)
def append(A,i):
    d=defaultdict(set)
    for (m,x,r,y),vals in A:
        for b in vals:
            for R,Y,v in lookup[i][r,y]:
                join=(b>>8)|v
                if (join&15).bit_count()<3 or (join>>4&15).bit_count()<3: continue
                new=(b&255)|(v&0xff00)|((b|v)&0xf0000)
                d[m,x,R,Y].add(new)
    return canon(d)

@lru_cache(None)
def below(A,B):
    b=dict(B)
    return all(key in b and all(any(x&y==x for y in b[key]) for x in vals) for key,vals in A)
def minimize(cases):
    # Positive supply masks and port colors: upward-monotone future tests.
    # Sorting by key count is only a speed optimization, not an inclusion test.
    ans={}
    for A,w in sorted(cases.items(),key=lambda z:(len(z[0]),len(z[1]),z[1])):
        if any(below(B,A) for B in ans): continue
        ans={B:t for B,t in ans.items() if not below(A,B)}
        ans[A]=w
    return ans
def ringsegment(w):
    F=[]; n=len(w)
    for j,u in enumerate(w):
        a,b=(j,j+1) if u%2==0 else (j+1,j)
        h=2*n+3+4*j
        p={0:0,1:1+2*a,2:2+2*a,5:1+2*b,4:2+2*b,3:h,6:h+1,7:h+2,8:h+3}
        F.extend(tuple(p[z] for z in f) for f in bases[u//2])
    return F,(1,2,2*n+1,2*n+2)
for i in range(4):
    for j in range(4):
        F,P=ringsegment((i,j))
        assert append(initial[i],j)==records(F,P,True)
print("four one-sector signature sizes (endpoint tuples,maximal joint supplies)",
      [(len(A),sum(len(v) for key,v in A)) for A in initial],
      "direct two-sector comparisons",16,flush=True)

# Separate the outside arcs of lengths 1 and 2 (already represented by
# actual finite rings) from the potentially unbounded case of length >=3.
D={A:(i,) for i,A in enumerate(initial)}
for _ in range(2):
    D=minimize({append(A,j):w+(j,) for A,w in D.items() for j in range(4)})
seen={}; steps=0; rounds=0
while D and time.monotonic()-start<175 and rounds<24:
    nxt=minimize(seen|D)
    fresh={A:w for A,w in nxt.items() if A not in seen}
    seen=nxt
    if not fresh: D={}; break
    D={}
    for A,w in fresh.items():
        for i in range(4):
            q=append(A,i); steps+=1
            if q not in seen: D.setdefault(q,w+(i,))
    rounds+=1
    print("depth,closed antichain so far,fresh,outgoing signatures,sec",
          rounds+2,len(seen),len(fresh),len(D),round(time.monotonic()-start,2),flush=True)
print("fixed point",not D,"transitions",steps,"representative lengths",dict(Counter(map(len,seen.values()))),
      "representative words",sorted(seen.values())[:80],
      "largest joint-supply table",max(sum(len(v) for key,v in A) for A in seen),
      "sec",round(time.monotonic()-start,2))
```
