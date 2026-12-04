```python
from itertools import permutations
from functools import lru_cache
from collections import deque, Counter

# Close the all-depth lobe antichain around a single root h=0.
# Recompute the representatives independently, retaining the actual
# colors of the first and last child vertices in every excursion.
bit = [1 << i for i in range(4)]
cap = lambda m: 15 if m.bit_count() >= 3 else m
M = [m for m in range(1,16) if cap(m)==m]
P = list(permutations(range(4)))
P0 = [p for p in P if p[0]==0]
pm = {p:[sum(bit[p[i]] for i in range(4) if m&bit[i]) for m in range(16)] for p in P}
down = {m:[k for k in M if k&m==k] for m in M}
def parse(w):
    stack=[[]]
    for ch in w:
        if ch=="[": stack.append([])
        elif ch=="]":
            t=tuple(stack.pop())
            stack[-1].append(t)
        else: stack[-1].append(ch)
    assert len(stack)==1
    return tuple(stack[0])

@lru_cache(None)
def excursion(h,b,n,body):
    # Output (new rim color, contribution to h, new rim mask).
    # All other vertices retired in this call met their demands.
    ans=set()
    for x in range(4):
        S={(x,b,bit[h]|bit[b],cap(n|bit[x]))}
        for ch in body:
            T=set()
            for a,y,m,k in S:
                if ch=="A":
                    for z in range(4):
                        if cap(m|bit[z])==15:
                            T.add((z,y,bit[a]|bit[y],cap(k|bit[z])))
                elif ch=="B":
                    for z in range(4):
                        if cap(k|bit[z])==15:
                            T.add((a,z,cap(m|bit[z]),bit[a]|bit[y]))
                else:
                    for z,l,f in excursion(a,y,k,ch):
                        T.add((a,z,cap(m|l),f))
            S=T
        for a,y,m,k in S:
            if cap(m|bit[h])==15:
                ans.add((y,cap(bit[b]|bit[x]|bit[a]|bit[y]),cap(k|bit[h])))
    return frozenset(ans)

reps=[(1,"B"),(2,"ABBA"),(3,"[[BBB]]"),(3,"A[BBB]A"),(3,"BBB"),
      (3,"ABAABB"),(3,"ABBAAB"),(3,"BAABBA"),(3,"BBAABA")]
inputs=[(b,n) for b in range(4) for n in M if n&1]
S=[(b,m,n) for b,n in inputs for m in M if m&bit[b]]
idx={s:i for i,s in enumerate(S)}
starts=sorted({min((p[b],pm[p][n]) for p in P0) for b,n in inputs})
def weaker(z,m,n):
    return [(z,l,k) for l in down[m] if l&bit[z] for k in down[n] if k&1]
def bitmap(states):
    return sum(1<<i for i in {idx[s] for s in states})

moves=[]
def put(name,c,rows):
    # Table lookup for eight parallel source states per byte.
    chunks=[]
    for i in range(0,len(rows),8):
        tab=[0]
        for row in rows[i:i+8]:
            tab += [v|row for v in tab]
        chunks.append(tab)
    moves.append((name,c,chunks))
rows=[]
for b,m,n in S:
    rows.append(bitmap(s for z in range(4) if cap(n|bit[z])==15
                       for s in weaker(z,cap(m|bit[z]),1|bit[b])))
put("B",1,rows)
sizes=[]
for d,w in reps:
    body=parse(w)
    rel={(b,n):{s for z,l,f in excursion(0,b,n,body) for s in weaker(z,l,f)}
         for b,n in inputs}
    sizes.append(sum(map(len,rel.values())))
    put("["+w+"]",d,[bitmap(s for z,l,f in rel[b,n] for s in weaker(z,cap(m|l),f))
                     for b,m,n in S])
print("independent representative sizes",sizes)
assert sizes==[750,750,1800,1125,1861,1494,1470,1485,1488]

N=len(S)
rowmask=(1<<N)-1
origin=sum(bitmap(weaker(b,bit[b],n))<<(j*N) for j,(b,n) in enumerate(starts))
accept=sum(bitmap((b,15,f) for f in M if f&n==n)<<(j*N)
           for j,(b,n) in enumerate(starts))
def step(K,chunks):
    out=0
    for j in range(len(starts)):
        row=(K>>(j*N))&rowmask
        dest=0
        for a,t in zip(row.to_bytes((N+7)//8,"little"),chunks):
            dest |= t[a]
        out |= dest<<(j*N)
    return out

# A singleton core has no lobes. For >1 core block, root at a cut
# vertex, hence >=2 lobes. For one block allow one lobe and >=1
# ordinary root B (the root itself has a rim edge in its fan).
initial=(0,0,False)
buckets={initial:{origin:""}}
q=deque([(initial,origin)])
expanded=0
while q:
    g,K=q.popleft()
    if K not in buckets[g]: continue
    w=buckets[g][K]
    expanded+=1
    r,k,free=g
    for name,d,chunks in moves:
        isB=name=="B"
        f=(min(3,r+d),min(2,k+(not isB)),free or isB)
        T=step(K,chunks)
        bucket=buckets.setdefault(f,{})
        if any((e&T)==e for e in bucket): continue
        for e in [e for e in bucket if e&T==T]: del bucket[e]
        bucket[T]=w+name
        q.append((f,T))
print("root states, cut orbits, expanded profiles, surviving profiles",
      N,len(starts),expanded,sum(map(len,buckets.values())))
for k in range(3):
    for free in (False,True):
        bucket=buckets.get((3,k,free),{})
        failures=[w for K,w in bucket.items() if not K&accept]
        print("rim>=3, lobes",("0","1","2+")[k],"has free rim advance",free,
              "minimal profiles",len(bucket),"failures",len(failures),failures[:3])
```
