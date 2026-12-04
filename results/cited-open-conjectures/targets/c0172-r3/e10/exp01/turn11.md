```python
from itertools import permutations
from functools import lru_cache
from collections import deque
import numpy as np

# Try to shorten the all-order certificate: replace all lobe profiles
# in each rim-length class by their intersection. Check induction, not
# just the nine representatives, before using that replacement.
bit=[1<<i for i in range(4)]
cap=lambda m: 15 if m.bit_count()>=3 else m
M=[m for m in range(1,16) if cap(m)==m]
S=[(a,b,m,n) for a in range(4) for b in range(4) for m in M if m&bit[b]
   for n in M if n&bit[a]]
I={s:i for i,s in enumerate(S)}
P=list(permutations(range(4)))
P0=[p for p in P if p[0]==0]
pm={p:[sum(bit[p[i]] for i in range(4) if m&bit[i]) for m in range(16)] for p in P}
weak=[[I[a,b,l,k] for l in M if l&bit[b] and l&m==l
       for k in M if k&bit[a] and k&n==k] for a,b,m,n in S]
def arcs(pairs):
    pr=[set() for _ in S]
    for i,j in pairs:
        for t in weak[j]: pr[t].add(i)
    ds=[j for j,x in enumerate(pr) if x]
    return (np.array(ds,dtype=int),np.array([i for j in ds for i in sorted(pr[j])],dtype=int),
            np.cumsum([0]+[len(pr[j]) for j in ds[:-1]]))
def step(v,op):
    ds,src,off=op
    out=np.zeros_like(v)
    if len(ds): out[ds]=np.bitwise_or.reduceat(v[src],off)
    return out
A=arcs((i,I[x,b,bit[a]|bit[b],cap(n|bit[x])]) for i,(a,b,m,n) in enumerate(S)
       for x in range(4) if cap(m|bit[x])==15)
B=arcs((i,I[a,x,cap(m|bit[x]),bit[a]|bit[b]]) for i,(a,b,m,n) in enumerate(S)
       for x in range(4) if cap(n|bit[x])==15)
inputs=[(b,n) for b in range(4) for n in M if n&1]
outputs=[(y,m,n) for a,y,m,n in S if a==0]
OI={s:j for j,s in enumerate(outputs)}
def pos(b,n,y,l,f): return len(outputs)*inputs.index((b,n))+OI[y,l,f]
triples=sorted({min((p[b],pm[p][n],p[x]) for p in P0)
                for b,n in inputs for x in range(4)})
orig=np.zeros(len(S),np.uint32)
for j,(b,n,x) in enumerate(triples):
    orig[weak[I[x,b,1|bit[b],cap(n|bit[x])]]]|=np.uint32(1<<j)
contr=[]
for j,(b,n,x) in enumerate(triples):
    row=[]
    for a,y,m,k in S:
        ans=0
        if cap(m|1)==15:
            d=cap(bit[b]|bit[x]|bit[a]|bit[y]); e=cap(k|1)
            for p in P0:
                for s in weak[I[0,p[y],pm[p][d],pm[p][e]]]:
                    _,z,l,f=S[s]
                    ans|=1<<pos(p[b],pm[p][n],z,l,f)
        row.append(ans)
    contr.append(row)
def close(v):
    ans=0
    for j,row in enumerate(contr):
        for i in np.flatnonzero(v&np.uint32(1<<j)): ans|=row[i]
    return ans
@lru_cache(None)
def lift(k):
    pairs=[]
    for i,(a,b,m,n) in enumerate(S):
        p=next(p for p in P if p[a]==0)
        inv=tuple(p.index(j) for j in range(4))
        row=(k>>(len(outputs)*inputs.index((p[b],pm[p][n]))))&((1<<len(outputs))-1)
        while row:
            t=row&-row; row-=t
            y,l,f=outputs[t.bit_length()-1]
            pairs.append((i,I[a,inv[y],cap(m|pm[inv][l]),pm[inv][f]]))
    return arcs(pairs)
def parse(w):
    st=[[]]
    for ch in w:
        if ch=="[": st.append([])
        elif ch=="]":
            t=tuple(st.pop())
            st[-1].append(t)
        else: st[-1].append(ch)
    return tuple(st[0])
@lru_cache(None)
def concrete(body):
    v=orig
    for x in body:
        v=step(v,A if x=="A" else B if x=="B" else lift(concrete(x)))
    return close(v)
words=[["B"],["ABBA"],["[[BBB]]","A[BBB]A","BBB","ABAABB","ABBAAB","BAABBA","BBAABA"]]
R=[]
for ws in words:
    k=concrete(parse(ws[0]))
    for w in ws[1:]: k&=concrete(parse(w))
    R.append(k)
print("common lower-bound relation sizes",list(map(int.bit_count,R)),flush=True)
def add(bucket,k,data):
    if any(e&k==e for e in bucket): return False
    for e in [e for e in bucket if e&k==k]: del bucket[e]
    bucket[k]=data
    return True
def key(v): return int.from_bytes(v.tobytes(),"little")
def induction(R):
    ops=[("A",0,A),("B",1,B)]+[(str(d),d,lift(t)) for d,t in enumerate(R,1)]
    H=[{} for _ in range(4)]; H[0][key(orig)]=(orig,"")
    q=deque([(0,key(orig))])
    while q:
        d,k=q.popleft()
        if k not in H[d]: continue
        v,w=H[d][k]
        for c,inc,op in ops:
            u=step(v,op); t=key(u); g=min(3,d+inc)
            if add(H[g],t,(u,w+c)): q.append((g,t))
    F=R.copy()
    examples=[]
    for d in (1,2,3):
        for v,w in H[d].values():
            t=close(v)
            if F[d-1]&~t and len(examples)<4: examples.append((d,w,(F[d-1]&~t).bit_count()))
            F[d-1]&=t
    print("open minima",list(map(len,H)),"intersection sizes",list(map(int.bit_count,F)),
          "strict losses",examples,flush=True)
    return F
for it in range(10):
    F=induction(R)
    if F==R: break
    R=F

# Test the root with ONLY these uniform lower bounds. Start and end at
# exactly the same rim color; output must justify the input rim mask.
starts=sorted({min((p[b],pm[p][n]) for p in P0) for b,n in inputs})
v=np.zeros(len(S),np.uint32)
acc=np.zeros_like(v)
for j,(b,n) in enumerate(starts):
    v[weak[I[0,b,bit[b],n]]]|=np.uint32(1<<j)
    for f in M:
        if f&n==n: acc[I[0,b,15,f]]|=np.uint32(1<<j)
g0=(0,0,False)
H={g0:{key(v):(v,"")}}
q=deque([(g0,key(v))])
while q:
    g,k=q.popleft()
    if k not in H[g]: continue
    v,w=H[g][k]; r,h,b=g
    for c,inc,op in [("B",1,B)]+[(str(d),d,lift(t)) for d,t in enumerate(R,1)]:
        u=step(v,op); t=key(u)
        f=min(3,r+inc),min(2,h+(c!="B")),b or c=="B"
        if add(H.setdefault(f,{}),t,(u,w+c)): q.append((f,t))
fails=[(g,w) for g,rows in H.items() if g[0]==3 and (g[1]!=1 or g[2])
       for v,w in rows.values() if not (v&acc).any()]
print("compressed induction stable",F==R,"root minima",sum(map(len,H.values())),
      "failed admissible root classes",fails[:12])
```
