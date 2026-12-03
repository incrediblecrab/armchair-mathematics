```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import gzip, hashlib, shutil
from pysat.solvers import Solver

work = Path(mkdtemp(prefix="mc4-ap8-oriented-"))
V = range(1,26)
pairs = list(combinations(V,2))
parent = [int(x,16) for x in
          "2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 ff0 fc0 7e0 290 1c8 a4 52 29 0 0 0 0 0 0".split()]

def formula(p):
    C=[]
    n=0
    def var():
        nonlocal n
        n+=1
        return n
    def add(*c):
        C.append(list(c))
    E={ij:var() for ij in pairs}
    def red(i,j):
        return E[min(i,j),max(i,j)]

    D={}
    for m in range(2,8):
        for d in range(m-1,24):
            for i in range(1,25-d):
                j=i+d
                z=D[m,i,j]=var()
                old=[] if d==m-1 else [D[m,i,j-1] if m%2==0 else D[m,i+1,j]]
                child=[] if m==2 else [D[m-1,i+1,j] if m%2==0 else D[m-1,i,j-1]]
                if old: add(-old[0],z)
                add(E[i,j],z,*[-h for h in child])
                add(-z,-E[i,j],*old)
                if child: add(-z,child[0],*old)
                if m>=4: add(-z,D[m-2,i,j])
    for (i,j),x in E.items():
        if j<25 and j-i>=7:
            add(x,-D[7,i+1,j])
    for i in range(1,25):
        x=E[i,25]
        if i<p: add(x)
        elif i==p or i>19: add(-x)
        else:
            h=D[6,i,24]
            add(-x,h)
            add(x,-h)

    # For every chord, its red common neighbours cannot occur on both
    # sides. On red chords orient i->j if the occupied side is outside
    # (i,j), and j->i if inside; if neither side is occupied choose either.
    # Every red triangle a<b<c is then oriented a->b->c->a.
    A={}
    for i,j in pairs:
        z=var()
        for b in range(i+1,j):
            add(-E[i,b],-E[b,j],z)
        for t in range(1,i):
            add(-E[t,i],-E[t,j],-z)
        for t in range(j+1,26):
            add(-E[i,t],-E[j,t],-z)
        x=E[i,j]
        f=A[i,j]=var()
        b=A[j,i]=var()
        add(-f,x); add(-b,x); add(-x,f,b)
        add(-f,-z); add(-b,z)
    for a,b,c,d in combinations(V,4):
        add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])

    def total(xs,cap,exact=True):
        if len(xs)==1: return xs
        h=len(xs)//2
        a,b=total(xs[:h],cap,exact),total(xs[h:],cap,exact)
        t=[var() for _ in range(min(cap,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                k=i+j
                if 0<k<=len(t):
                    add(*([-a[i-1]] if i else []),*([-b[j-1]] if j else []),t[k-1])
                if exact and k<len(t):
                    add(-t[k],*([a[i]] if i<len(a) else []),
                        *([b[j]] if j<len(b) else []))
        for lo,hi in zip(t,t[1:]): add(-hi,lo)
        return t

    def or_scan(xs):
        res=[]
        for x in xs:
            if not res:
                res.append(x)
            else:
                y=var()
                add(-res[-1],y); add(-x,y); add(-y,res[-1],x)
                res.append(y)
        return res

    deficits=[]
    for v in V:
        U=[i for i in V if i!=v]
        for g in ({i:A[v,i] for i in U},{i:A[i,v] for i in U}):
            # Each in- or out-neighbourhood is a blue clique, because
            # every red triangle is cyclically oriented.
            for i,j in combinations(U,2):
                add(-g[i],-g[j],-E[i,j])
            xs=[g[i] for i in U]
            size=total(xs,8)
            add(-size[7])
            deficits.extend(-s for s in size[:7])
            full=size[6]
            # In a blue 7-clique with maximum j, its minimum MUST be the
            # leftmost blue predecessor of j: otherwise prepend the earlier
            # blue neighbour to the right-starting AP7 on the clique.
            pre=or_scan(xs)
            suf=or_scan(xs[::-1])[::-1]
            for t,j in enumerate(U):
                for h in range(t):
                    i=U[h]
                    add(-full,-g[j],E[i,j],pre[h],*([suf[t+1]] if t+1<len(U) else []))
            if v!=25:
                if p in g and p!=25:
                    add(-full,-g[25],g[p])
                else:
                    add(-full,-g[25])
    # At most 129 blue edges (six alternating extreme-edge peelings).
    # Deficit across the 50 oriented cliques is 350-2*red_edges <= 8.
    add(-total(deficits,9,False)[8])
    return n,C,E

def enumerate_masks(rows):
    R=[[0]*26 for _ in range(26)]
    for i,x in enumerate(rows,1):
        assert 0<=x<1<<(25-i)
        for j in range(i+1,26):
            R[i][j]=R[j][i]=(x>>(j-i-1))&1
    n4=nr=n8=nb=0
    for a,b,c,d in combinations(V,4):
        n4+=1
        nr+=R[a][b]&R[b][c]&R[c][d]&R[d][a]
    for a,b,c,d,e,f,g,h in combinations(V,8):
        n8+=1
        nb+=not (R[a][h]|R[h][b]|R[b][g]|R[g][c]|R[c][f]|R[f][d]|R[d][e])
    return n4,nr,n8,nb

def prove(p,n,C,lines):
    cnf=("p cnf %d %d\n"%(n,len(C))+"".join(" ".join(map(str,c))+" 0\n" for c in C)).encode()
    drup="".join(line+"\n" for line in lines).encode()
    for ext,data in [("cnf",cnf),("drup",drup)]:
        (work/f"p{p}.{ext}.gz").write_bytes(gzip.compress(data,compresslevel=1,mtime=0))
    with Solver(name="m22") as chk:
        root=any(not chk.add_clause(c,no_return=False) for c in C)
        adds=0
        if not root:
            for line in lines:
                if not line or line.startswith("d"): continue
                q=list(map(int,line.split()))
                assert q.pop()==0
                ok,_=chk.propagate(assumptions=[-x for x in q])
                assert not ok,("not RUP",p,adds,q)
                adds+=1
                if not q or not chk.add_clause(q,no_return=False): break
            else:
                raise RuntimeError(("no refutation",p))
    print("CHECKED",p,"RUP additions",adds,"CNF/DRUP SHA256",
          hashlib.sha256(cnf).hexdigest(),hashlib.sha256(drup).hexdigest(),flush=True)

print("Artifact directory:",work,flush=True)
start=monotonic()
checked=set()
for p in [25,*range(24,0,-1)]:
    if monotonic()-start>235: break
    n,C,E=formula(p)
    if p==25: print("variables and clauses (all-red):",n,len(C),flush=True)
    t=monotonic()
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.set_phases([x if (parent[i-1]>>(j-i-1))&1 else -x
                      for (i,j),x in E.items() if j<25])
        s.conf_budget(180000 if p>=9 else 90000)
        ans=s.solve_limited()
        print("p",p,ans,"conflicts",s.accum_stats()["conflicts"],
              "seconds",round(monotonic()-t,2),flush=True)
        if ans is False:
            prove(p,n,C,s.get_proof())
            checked.add(p)
        elif ans is True:
            M=set(s.get_model())
            rows=[sum(1<<(j-i-1) for j in range(i+1,26) if E[i,j] in M) for i in V]
            counts=enumerate_masks(rows)
            print("MASKS",*(f"{x:x}" for x in rows),"COUNTS",counts,flush=True)
            assert counts==(12650,0,1081575,0)
            (work/"witness.txt").write_text(" ".join(f"{x:x}" for x in rows)+"\n")
            break
print("Checked UNSAT:",sorted(checked),"elapsed",round(monotonic()-start,1),flush=True)
```
