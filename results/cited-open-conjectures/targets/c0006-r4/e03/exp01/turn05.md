```python
from itertools import combinations, product
from functools import lru_cache
from time import monotonic
from math import comb
from hashlib import sha256
from pysat.formula import IDPool
from pysat.solvers import Solver

# Height 7: group the eight gaps of a marked longest path into four
# adjacent pairs. A profile counts extras in these pairs, not individual
# gaps. Only three of the seven path positions are fixed by a profile.
h, Q = 7, 16
deadline = monotonic() + 245

@lru_cache(None)
def base(n):
    p = IDPool()
    E = {ij:p.id(("E",*ij)) for ij in combinations(range(n),2)}
    C = []
    one = p.id("true")
    C.append([one])
    def add(*ls):
        if one not in ls:
            C.append([x for x in ls if x != -one])
    def V(k,i,j):
        return p.id((k,i,j))
    def T(j,r):
        if r <= 1: return one
        if r > min(j+1,h): return -one
        return V("prefix",j,r)
    def U(j,r):
        if r <= 1: return one
        if r > min(n-j,h): return -one
        return V("suffix",j,r)

    for j in range(n):
        ws=[]
        for r in range(2,min(h,j+1)+1):
            add(-T(j,r),T(j,r-1))
        for r in range(2,min(h,n-j)+1):
            add(-U(j,r),U(j,r-1))
            add(-U(j,r),-T(j,h+2-r))
        for i in range(j):
            w=V("pred",i,j)
            ws.append(w)
            add(-w,E[i,j])
            for r in range(1,min(h,i+1)+1):
                add(-E[i,j],-T(i,r),T(j,r+1))
            for r in range(3,min(h,j+1)+1):
                add(-w,-T(j,r),T(i,r-1))
            for r in range(1,min(h,n-j)+1):
                add(-E[i,j],-U(j,r),U(i,r+1))
        add(-T(j,2),*ws)

    for i,m,j in combinations(range(n),3):
        add(-E[i,m],-E[m,j],V("P",i,j))
        if m-i>=2 and j-m>=2:
            add(-V("P",i,m),-V("P",m,j),-E[i,j])
    for j in range(n):
        for i in range(1,j):
            add(E[i-1,j],V("L",i,j))
            if i>1: add(-V("L",i-1,j),V("L",i,j))
        for i in range(j-1):
            add(E[i,j-1],V("D",i,j))
            if j>i+2: add(-V("D",i,j-1),V("D",i,j))
    for b in range(1,n):
        for e in range(b+3,n-1):
            o,u=V("outer",b,e),V("inner",b,e)
            add(-V("L",b,e+1),E[b,e+1],o)
            if e+1<n-1: add(-V("outer",b,e+1),o)
            add(-V("D",b+1,e),E[b+1,e],u)
            if b+1<=e-3: add(-V("inner",b+1,e),u)
            add(-o,-u,E[b,e])
    for i in range(n):
        for b,c,d,e in combinations(range(i+1,min(n,i+10)),4):
            add(-E[i,b],-E[b,c],-E[c,d],-E[d,e],-E[i,e])
        for b,c,d,e,f in combinations(range(i+1,min(n,i+10)),5):
            add(E[i,f],E[b,f],E[b,e],E[c,e],E[c,d])
    return C,E,p,one,T,U

def instance(q):
    n=h+sum(q)
    B,E,p,one,T,U=base(n)
    C=B.copy()
    def add(*ls):
        if one not in ls: C.append([x for x in ls if x != -one])
    S=[]
    for r in range(h):
        k=r//2
        lo=r+sum(q[:k])
        hi=lo+q[k]
        row={j:p.id(("mark",r,j)) for j in range(hi if r%2 else lo,hi+1)}
        S.append(row)
        add(*row.values())
        for s,z in combinations(row.values(),2): add(-s,-z)
        for j,s in row.items():
            add(-s,T(j,r+1))
            add(-s,-T(j,r+2))
            add(-s,U(j,h-r))
            add(-s,-U(j,h-r+1))
    # Mark the lexicographically first longest path. After retaining
    # the marked path and deleting arbitrary extras, it is still the
    # lexicographically first longest path in the induced order.
    for j,s in S[0].items():
        for x in range(j): add(-s,-U(x,h))
    for r in range(1,h):
        for i,s in S[r-1].items():
            for j,z in S[r].items():
                if i>=j:
                    add(-s,-z)
                    continue
                add(-s,-z,E[i,j])
                for x in range(i+1,j):
                    add(-s,-z,-E[i,x],-U(x,h-r))
    for r in range(h-4):
        for i,s in S[r].items():
            for j,z in S[r+4].items():
                if j>=i+4: add(-s,-z,-E[i,j])
    return C,E,S

def rup(C,proof):
    steps=0
    with Solver(name="m22",bootstrap_with=C) as ck:
        for line in proof:
            if line.startswith("d"): continue
            ls=list(map(int,line.split()))
            assert ls and ls[-1]==0
            c=ls[:-1]
            assert not ck.propagate(assumptions=[-x for x in c])[0]
            steps+=1
            if not c: return steps
            ck.add_clause(c)
        assert not ck.propagate()[0]
        return steps

def certificate(n,mask):
    R={e for i,e in enumerate(combinations(range(n),2)) if mask>>i&1}
    red=sum((a,b) in R and (b,c) in R and (c,d) in R and (d,e) in R and (a,e) in R
            for a,b,c,d,e in combinations(range(n),5))
    blue=sum((a,f) not in R and (b,f) not in R and (b,e) not in R and
             (c,e) not in R and (c,d) not in R for a,b,c,d,e,f in combinations(range(n),6))
    # Compute the canonical path independently, without using SAT ranks.
    paths={}
    for i in reversed(range(n)):
        paths[i]=min([(i,)] + [(i,)+paths[j] for j in range(i+1,n) if (i,j) in R],
                     key=lambda z:(-len(z),z))
    path=min(paths.values(),key=lambda z:(-len(z),z))
    return red,blue,path

def below(x,y):
    return all(a<=b for a,b in zip(x,y))

# Previously checked bounds g[0:2]<=4, g[6:8]<=4, both halves <=9.
targets=[(a,b,c,d) for a,b,c,d in product(range(5),range(10),range(10),range(5))
         if a+b+c+d==Q and a+b<=9 and c+d<=9]
print("height 7 initial grouped profiles",len(targets),flush=True)
universe={q for t in targets for q in product(*(range(v+1) for v in t))
          if sum(q)>=Q-5}
cover={q:{t for t in targets if below(q,t)} for q in universe}
remaining=set(targets)
forbidden=[]
sat=[]
unknown={}
steps_total=0
digest=sha256()
largest=0
while remaining and monotonic()<deadline:
    options=[]
    for q,cs in cover.items():
        if unknown.get(q,0)>=2 or any(below(q,s) for s in sat): continue
        hits=len(remaining & cs)
        if hits:
            score=hits*1.35**(sum(q)-(Q-5))/(1+12*unknown.get(q,0))
            options.append((score,sum(q),q))
    if not options: break
    _,_,q=max(options)
    n=h+sum(q)
    C,E,S=instance(q)
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(3500 if q not in unknown else 24000)
        ans=s.solve_limited()
        if ans is None:
            unknown[q]=unknown.get(q,0)+1
        elif ans:
            pos=set(s.get_model())
            mask=sum(1<<i for i,v in enumerate(E.values()) if v in pos)
            red,blue,path=certificate(n,mask)
            marked=tuple(next(j for j,v in row.items() if v in pos) for row in S)
            assert red==blue==0 and path==marked
            sat=[x for x in sat if not below(x,q)]+[q]
            if n>largest or n==23:
                largest=n
                print("SAT",n,h,q,hex(mask),"path",path,
                      f"MC5 {red}/{comb(n,5)} AP6 {blue}/{comb(n,6)}",flush=True)
            if n==23: break
        else:
            proof=s.get_proof() or []
            steps=rup(C,proof)
            steps_total+=steps
            digest.update(repr(q).encode()+b"\n"+("\n".join(proof)+"\n").encode())
            forbidden.append(q)
            remaining.difference_update(cover[q])
            if len(forbidden)%10==0 or not remaining:
                print("checked blockers",len(forbidden),"remaining",len(remaining),flush=True)

print("height",h,"remaining grouped profiles",sorted(remaining),flush=True)
print("checked coordinatewise blockers",forbidden,flush=True)
print("RUP additions",steps_total,"combined sha256",digest.hexdigest(),
      "23-vertex witness",largest==23,flush=True)
```
