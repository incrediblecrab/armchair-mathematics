```python
from itertools import combinations
from functools import cache
from collections import Counter, defaultdict

p = 19
@cache
def parts(n,hi):
    if not n:
        return ((),)
    return tuple((j,)+a for j in range(1,min(n,hi)+1) for a in parts(n-j,j))

@cache
def ratio(a,b):
    return min(d*((a+d-1)//d+(b+d-1)//d-1) for d in (1,2,3,6,9,18))

@cache
def layers(A,B):
    return tuple(max((ratio(sum(x>=i for x in A),sum(y>=j for y in B))
                      for i in range(1,A[0]+1) for j in range(1,B[0]+1)
                      if i+j-1>=h),default=0) for h in range(1,A[0]+B[0]))

@cache
def inc(s,b):
    if not s:
        return ((),)
    return tuple((j,)+a for j in range(b+1) for a in inc(s-1,b-j))

@cache
def profiles(s):
    choices=sorted((n,P) for n in range(1,18-s) for P in parts(n,3))
    def rec(n,s,i,P):
        if not s:
            if not n:
                yield P
            return
        for j in range(i,len(choices)):
            m,Q=choices[j]
            if m*s>n:
                break
            yield from rec(n-m,s-1,j,P+(Q,))
    return tuple(rec(16,s,0,()))

@cache
def allocs(s):
    ans=[]
    for P in profiles(s):
        ns=tuple(map(sum,P))
        base=tuple(2+v[0] for v in P)
        slack=18-sum(base)
        if slack<0:
            continue
        pairs=[(i,j,layers(P[i],P[j])) for i,j in combinations(range(s),2)]
        if sum(max(0,max((q[h] if h<len(q) else 0) for _,_,q in pairs)-(s-2))
               for h in range(max(len(q) for _,_,q in pairs)))>slack:
            continue
        for a in inc(s,slack):
            k=tuple(x+y for x,y in zip(base,a))
            e=18-sum(k)
            if any(n>e+(s-2)*v[0] or n>{3:3,4:6}.get(t,19)
                   for n,v,t in zip(ns,P,k)):
                continue
            if any(P[i]==P[i+1] and k[i]>k[i+1] for i in range(s-1)):
                continue
            if s==3 and any(k[i]==3 and ns[i]*(ns[j]-e)>ns[j]
                            for i in range(s) for j in range(s) if i!=j):
                continue
            need=[0]*5
            for i,j,q in pairs:
                for h,num in enumerate(q,1):
                    need[h-1]=max(need[h-1],num-sum(k[l]>=h for l in range(s)
                                                     if l!=i and l!=j))
            if sum(need)<=e:
                ans.append((P,k,e))
    return ans

alloc={s:allocs(s) for s in range(3,7)}
assert [len(alloc[s]) for s in alloc]==[9,129,273,2]
byq=defaultdict(set)
for s in alloc:
    for P,k,e in alloc[s]:
        byq[s+e].add(tuple(sorted(map(len,P),reverse=True)))
print("padded quotient ray counts and minimum support sizes:",
      [(q,1+min(map(sum,z))) for q,z in sorted(byq.items())],flush=True)

# Every support contains a triangle. Normalize its marked axial vertex to 0
# and its other vertices to (1,0),(0,1). W contains these three chord rays.
xy=[(x,y) for x in range(p) for y in range(p)]
def ray(x,y):
    return y*pow(x,-1,p)%p if x%p else 19
line=[[0]*20 for _ in xy]
for i,(x,y) in enumerate(xy):
    for j,(u,v) in enumerate(xy):
        if j!=i:
            line[i][ray(u-x,v-y)] |= 1<<j
table=[]
for row in line:
    chunks=[]
    for h in range(0,20,5):
        d=[0]*32
        for t in range(1,32):
            bit=t&-t
            d[t]=d[t-bit]|row[h+bit.bit_length()-1]
        chunks.append(d)
    table.append(chunks)

fixed={0,18,19}
swap=[19 if i==0 else 0 if i==19 else pow(i,-1,p) for i in range(20)]
tri=(1<<0)|(1<<19)|(1<<1)
passsh={}
for q,patterns in sorted(byq.items()):
    threshold=min(map(sum,patterns))+1
    shapes=set()
    nmask=nleaf=0
    for extra in combinations(sorted(set(range(20))-fixed),q-3):
        W=tuple(sorted(fixed.union(extra)))
        if tuple(sorted(swap[i] for i in W))<W:
            continue
        nmask+=1
        mask=sum(1<<i for i in W)
        a,b,c,d=[(mask>>h)&31 for h in (0,5,10,15)]
        def adj(i):
            t=table[i]
            return t[0][a]|t[1][b]|t[2][c]|t[3][d]
        poss=adj(0)&adj(19)&adj(1)
        if 3+poss.bit_count()<threshold:
            continue
        nb={}
        z=poss
        while z:
            bit=z&-z
            z-=bit
            nb[bit]=adj(bit.bit_length()-1)&poss

        def bk(R,P,X,n):
            global nleaf
            if n+P.bit_count()<threshold:
                return
            if not P:
                if not X:
                    nleaf+=1
                    h=tuple(sorted((v for w in W if (v:=(line[0][w]&R).bit_count())),
                                   reverse=True))
                    shapes.add(h)
                return
            # Any pivot in P union X is valid.
            z=P|X
            pivot=z&-z
            branch=P&~nb[pivot]
            while branch:
                bit=branch&-branch
                branch-=bit
                bk(R|bit,P&nb[bit],X&nb[bit],n+1)
                P-=bit
                X|=bit
                if n+P.bit_count()<threshold:
                    break
        bk(tri,poss,0,3)
    def fits(x,y):
        return len(x)<=len(y) and all(a<=b for a,b in zip(x,y))
    passsh[q]={x for x in patterns if any(fits(x,y) for y in shapes)}
    print("q",q,"triangle-normalized W",nmask,"maximal cliques at threshold",nleaf,
          "occupancy-length patterns",len(patterns),"fitting",len(passsh[q]),
          "largest clique at threshold",max((1+sum(y) for y in shapes),default=None),
          flush=True)

for s in alloc:
    left=[(P,k,e) for P,k,e in alloc[s]
          if tuple(sorted(map(len,P),reverse=True)) in passsh[s+e]]
    print("r,s",(3,s),"profiles after geometric support filter",len({P for P,k,e in left}),
          "allocations",len(left),"by e",dict(sorted(Counter(e for P,k,e in left).items())),
          flush=True)
    if len(left)<=20:
        for x in left:
            print("  ",x)
```
