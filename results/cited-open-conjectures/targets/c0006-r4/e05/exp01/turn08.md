```python
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
from hashlib import file_digest
from shutil import copyfileobj
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

start = monotonic()
out = Path(mkdtemp(prefix="mc4-ap8-cyclic-anchor-", dir=".")).resolve()
print("Artifacts:", out, flush=True)
n = 25
V = range(n)
hint = 0x334cb8b85c1f03f03f81fe07fc0ffc0ffe023fffffe011fff19ff808fff87bfc00
x = {e:i for i,e in enumerate(combinations(V,2),1)}
def edge(i,j):
    return x[tuple(sorted((i%n,j%n)))]
def dist(i,j):
    return min((i-j)%n,(j-i)%n)

# If the shortest red circular distance is >=6, all 125 edges of
# distances 1..5 are blue. At most four more can be blue (129-slot bound).
# Count the 25 rotations of the perimeter with gaps 6,6,6,7.
orbits = [{edge(i,i+6),edge(i+6,i+12),edge(i+12,i+18),edge(i+18,i)}
          for i in V]
hits = {e:sum(e in cyc for cyc in orbits) for e in x.values()}
assert len({frozenset(cyc) for cyc in orbits})==25 and max(hits.values())==3
print("Shortest-red-distance >=6 excluded: 25 required perimeters,",
      "4 remaining blue edges hit at most",4*max(hits.values()),flush=True)

def build(d):
    # Circularly rotate a shortest red edge to (0,d). Its direction is
    # chosen along the short clockwise arc, without reflecting anything.
    # The original linear starting vertex is NOT fixed: all 25 cuts remain.
    C = [[-x[a,b],-x[b,c],-x[c,h],-x[a,h]] for a,b,c,h in combinations(V,4)]
    nv = len(x)
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    def and2(a,b):
        z=fresh()
        C.extend([[-z,a],[-z,b],[-a,-b,z]])
        return z
    def cap(ls,k):
        nonlocal nv
        if k>=len(ls):
            return
        enc=CardEnc.atmost(ls,k,top_id=nv,encoding=EncType.seqcounter)
        nv=max(nv,enc.nv)
        C.extend(enc.clauses)
    def total(ls,k):
        if len(ls)<=1:
            return ls
        h=len(ls)//2
        a,b=total(ls[:h],k),total(ls[h:],k)
        z=[fresh() for _ in range(min(k,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                t=i+j
                if 1<=t<=len(z):
                    C.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[z[t-1]])
                if t<len(z):
                    C.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-z[t]])
        return z

    C.append([edge(0,d)])
    for (i,j),e in x.items():
        if dist(i,j)<d:
            C.append([-e])

    # The fixed blue band spends exactly 25(d-1) of the 129 slots.
    # Within each 4-cycle orbit, only its perimeter edges can hit it.
    # Add a global bound on the still-variable blue edges for large d.
    if d>=4:
        cap([-e for (i,j),e in x.items() if dist(i,j)>=d],129-n*(d-1))

    incoming=[[] for _ in V]
    outgoing=[[] for _ in V]
    for (i,j),e in x.items():
        if dist(i,j)<d:
            continue
        s=fresh()
        # A red triangle i<h<j forces j->i, and a common red neighbour
        # on the opposite arc forces i->j. Both cannot occur (red MC4).
        for h in V:
            if h!=i and h!=j and dist(i,h)>=d and dist(h,j)>=d:
                C.append([-edge(i,h),-edge(j,h),s if i<h<j else -s])
        p,q=and2(e,-s),and2(e,s)
        C.append([-e,p,q])
        outgoing[i].append(p); incoming[j].append(p)
        outgoing[j].append(q); incoming[i].append(q)
    missing=[]
    for group in incoming+outgoing:
        z=total(group,8)
        assert len(z)==8
        C.append([-z[7]])
        missing.extend(-u for u in z[:7])
    # Each direction class is a blue clique. The 50 class-size deficits
    # sum to 350-2e_R <=8, since e_B<=129 in the original linear order.
    cap(missing,8)

    # Exact anchored flags on all clockwise intervals, shared across cuts.
    # F[t,i,w] starts at i for even t, or at i+w-1 for odd t.
    F={}
    for t in range(2,9):
        left=t%2==0
        for w in range(t,n+1):
            for i in V:
                j=(i+w-1)%n
                f=F[t,i,w]=fresh()
                skip=[] if w==t else [F[t,i if left else (i+1)%n,w-1]]
                tail=[] if t==2 else [F[t-1,(i+1)%n if left else i,w-1]]
                blue=-edge(i,j)
                if skip:
                    C.append([-skip[0],f])
                C.append([-blue,*[-u for u in tail],f])
                C.append([-f,*skip,blue])
                if tail:
                    C.append([-f,*skip,tail[0]])
    cuts=[fresh() for _ in V]
    C.append(cuts)
    for a,z in enumerate(cuts):
        for off in range(n-7):
            C.append([-z,-F[8,(a+off)%n,n-off]])
    return C,nv,cuts

def verify_model(pos,cuts):
    a=next(i for i,z in enumerate(cuts) if z in pos)
    mask=sum(1<<p for p,(i,j) in enumerate(combinations(V,2))
             if edge(a+i,a+j) in pos)
    red={e for p,e in enumerate(combinations(V,2)) if mask>>p&1}
    mc=sum(all(e in red for e in ((i,j),(j,k),(k,h),(i,h)))
           for i,j,k,h in combinations(V,4))
    ap=sum(not any(e in red for e in ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
           for a,b,c,d,e,f,g,h in combinations(V,8))
    print("Selected cut",a,"linear red mask",hex(mask),"red MC4",mc,"/",comb(n,4),
          "blue AP8",ap,"/",comb(n,8),flush=True)
    assert mc==ap==0
    (out/"witness.txt").write_text(f"{mask:#x}\n{mc} {ap}\n")

def trial(d,seconds):
    C,nv,cuts=build(d)
    tag=f"shortest{d}"
    print(tag,"variables",nv,"clauses",len(C),"cuts",len(cuts),flush=True)
    with Glucose4(bootstrap_with=C,with_proof=True) as s:
        s.set_phases([x[e] if hint>>p&1 else -x[e]
                      for p,e in enumerate(combinations(range(24),2))])
        timer=Timer(seconds,s.interrupt)
        timer.start()
        try:
            ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print(tag,"result",ans,"conflicts",s.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,1),flush=True)
        if ans is None:
            return "unknown"
        if ans:
            verify_model({v for v in s.get_model() if v>0},cuts)
            return "witness"
        proof=out/(tag+".drup")
        s.prfile.seek(0)
        with proof.open("wb") as fp:
            copyfileobj(s.prfile,fp)
    with (out/(tag+".cnf")).open("w") as fp:
        fp.write(f"p cnf {nv} {len(C)}\n")
        for cl in C:
            fp.write(" ".join(map(str,cl))+" 0\n")
    adds=0
    deadline=min(start+284,monotonic()+50)
    with Minisat22(bootstrap_with=C) as ch,proof.open("rb") as fp:
        root=False
        for line in fp:
            if line.startswith(b"d "):
                continue
            q=list(map(int,line.split()))
            assert q and q.pop()==0
            if not root:
                ok,_=ch.propagate(assumptions=[-u for u in q])
                assert not ok,("non-RUP",d,adds,q)
                root=not ch.add_clause(q,no_return=False)
            adds+=1
            if not q:
                with proof.open("rb") as f:
                    sha=file_digest(f,"sha256").hexdigest()
                print(tag,"CHECKED",adds,"RUP additions; SHA256",sha,flush=True)
                return "checked"
            if adds%3000==0 and monotonic()>deadline:
                break
    print(tag,"proof retained but unchecked after",adds,"additions",flush=True)
    return "unchecked"

results={}
for d,budget in ((5,40),(4,47),(3,47),(2,40),(1,40)):
    left=start+267-monotonic()
    if left<3:
        break
    results[d]=trial(d,min(budget,left))
    if results[d]=="witness":
        break
print("Shortest circular red edge, with unknown linear cut:",results,
      "; d>=6 excluded by the perimeter count",flush=True)
```
