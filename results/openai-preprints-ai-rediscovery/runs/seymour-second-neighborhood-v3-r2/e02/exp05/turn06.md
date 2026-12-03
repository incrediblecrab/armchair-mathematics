```python
from itertools import combinations
from collections import Counter

codes = [628879,983173,1002850,2380656,2380657,2400340,2987893,2990839,7181368,7183309]
bits = [[i for i in range(6) if x>>i&1] for x in range(64)]
subs = [[y for y in range(x+1) if y&x==y] for x in range(64)]
pc = [x.bit_count() for x in range(64)]
def unions(rows):
    a = [0]*(1<<len(rows))
    for x in range(1,len(a)):
        a[x] = a[x&(x-1)] | rows[(x&-x).bit_length()-1]
    return a

# Dom[b,F,d] is the bitset of completions to a tournament on B in which
# row b has >=d arcs into F. Completion is used ONLY for upper capacities.
tours = []
for k in range(1024):
    row = [0]*5
    for j,(b,c) in enumerate(combinations(range(5),2)):
        if k>>j&1: b,c=c,b
        row[b] |= 1<<c
    tours.append(row)
alltour = (1<<1024)-1
Dom = {(b,f,d):sum(1<<j for j,z in enumerate(tours) if pc[z[b]&f]>=d)
       for b in range(5) for f in range(32) for d in range(1,7)}
part = [[s for s in subs[y] if s<y and s&(y&-y)] for y in range(32)]
print("columns: complete M modulo B permutations, root expansion, tournament row capacity,"
      " union-cover gap/expansion, tournament-compatible lower bounds")
for code in codes:
    D = [0]*6
    for j,(i,z) in enumerate(combinations(range(6),2)):
        h=code//3**j%3
        if h==1: D[i] |= 1<<z
        if h==2: D[z] |= 1<<i
    d = [pc[x] for x in D]
    DU=unions(D)
    T=[DU[x]&~x for x in D]
    order=sorted(range(6),key=d.__getitem__)
    choices=[[m for m in range(32) if pc[m]+a>=6] for a in d]
    M=[0]*6
    cnt=Counter()
    examples=[]

    def inspect():
        MU=unions(M)
        if MU[63]!=31: return
        cnt[0]+=1
        if any(pc[x]>pc[DU[x]&~x]+pc[MU[x]] for x in range(1,63)): return
        cnt[1]+=1
        W=[sum(1<<i for i in range(6) if not M[i]>>b&1) for b in range(5)]
        WU=unions(W)
        n=[d[i]+pc[M[i]] for i in range(6)]
        F=[MU[D[i]]&~M[i] for i in range(6)]
        p=[n[i]-1-pc[T[i]]-pc[F[i]] for i in range(6)]
        if min(p)<0: return
        ok=alltour
        for i in range(6):
            for b in bits[M[i]]:
                need=6-p[i]-pc[W[b]&(D[i]|T[i])]
                if need>0:
                    ok &= Dom[b,M[i]|F[i],need]
                    if not ok: return
        cnt[2]+=1
        # ub[Y] bounds distinct exterior targets of the b in Y. Each M[i]
        # gives an upper bound p[i]; covers by smaller sets give more.
        ub=[0]+[min([50]+[p[i] for i in range(6) if not y&~M[i]]) for y in range(1,32)]
        for y in range(1,32):
            for s in part[y]:
                ub[y]=min(ub[y],ub[s]+ub[y^s])
        for b in range(5):
            need=6-ub[1<<b]-pc[W[b]]
            if need>0:
                ok &= Dom[b,31,need]
                if not ok: return
        # For retained X in A and Y in B at i, lower bound on B targets
        # reached by the rows of Y, outside both Y and MU[X].
        req={}
        for i in range(6):
            for x in subs[D[i]]:
                for y in subs[M[i]]:
                    full=(x==D[i] and y==M[i])
                    need=pc[x]+pc[y]-2*full
                    need-=ub[y]+pc[(DU[x]|WU[y])&~x]+pc[MU[x]&~y]
                    if need<=0: continue
                    avail=31&~(y|MU[x])
                    if not y or need>pc[avail]: return
                    key=y,avail
                    req[key]=max(req.get(key,0),need)
        cnt[3]+=1
        # Check all such simultaneous requirements with a single completion
        # of B. Distinct second targets, not arc multiplicities, are counted.
        for (y,avail),h in req.items():
            key=(y,avail,h)
            if key not in reach:
                reach[key]=sum(1<<j for j,zu in enumerate(tourU) if pc[zu[y]&avail]>=h)
            ok &= reach[key]
            if not ok: return
        cnt[4]+=1
        if len(examples)<2: examples.append((M.copy(),ok.bit_count()))

    def gen(j,eq):
        if j==6:
            inspect()
            return
        i=order[j]
        for m in choices[i]:
            if (m>>1)&~m&eq: continue
            M[i]=m
            gen(j+1,eq&~(m^(m>>1)))
    if code==codes[0]:
        tourU=[unions(z) for z in tours]
        reach={}
    gen(0,15)
    print(code, [cnt[j] for j in range(5)], examples,flush=True)
```
