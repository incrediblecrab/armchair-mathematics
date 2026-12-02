```python
from itertools import combinations, combinations_with_replacement
from threading import Timer
from time import monotonic
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
import base64, json, lzma, shutil, subprocess
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
wd = Path(mkdtemp(prefix="m13-profiles-"))
V = range(13)
ALL = 8191
deletions = [(s,sum(1<<v for v in s)) for k in range(3) for s in combinations(V,k)]
# The last two coordinates count degree-two rows and columns in X->Y.
patterns = [(5,8,0,3,0,0),(6,7,0,3,0,0),(6,7,0,4,0,1),
            (6,7,0,4,1,1),(6,7,0,4,0,0),(6,7,0,4,1,0),(6,6,1,2,0,0)]
representatives = ["02 11 20","02 11 20","02 11 20 30","02 10 11 20",
                   "03 12 21 30","03 12 20 21","01 10"]
(wd/"patterns.json").write_text(json.dumps(list(zip(patterns,representatives))))

def build(pat):
    x,y,z,t,nr,nc = pat
    X,Y = tuple(range(x)),tuple(range(x,x+y))
    O,I = tuple(i for i in V if i not in X),tuple(i for i in V if i not in Y)
    hm = len(O)+len(I)-2
    hn = max(x,y)+4*z+t
    F,p = [],IDPool()
    A = {(i,j):p.id() for i in V for j in V if i!=j}
    E = tuple((u,v) for u in O for v in I if u!=v)
    H = [A[e] for e in E]
    def ub(l,k,g=()):
        if k>=len(l): return
        if k<0: F.append(list(g)); return
        if k==0: F.extend([*g,-a] for a in l); return
        cc=CardEnc.atmost(lits=list(l),bound=k,vpool=p,encoding=EncType.seqcounter)
        F.extend([*g,*c] for c in cc.clauses)
    def lb(l,k,g=()): ub([-v for v in l],len(l)-k,g)
    def eq(l,k,g=()): ub(l,k,g); lb(l,k,g)
    def one(l):
        F.append(list(l))
        F.extend([-a,-b] for a,b in combinations(l,2))
    top=p.id()
    ub(H,hm); lb(H,hn)
    if hn==hm: F.append([top])
    else: lb(H,hm,[-top]); ub(H,hm-1,[top])
    for v in V:
        for out,low,sur in [(1,v in X,hm-y-4*z-t),(0,v in Y,hm-x-4*z-t)]:
            d=[A[v,w] if out else A[w,v] for w in V if w!=v]
            lb(d,3 if low else 4); ub(d,3 if low else 4+sur)
    # Leave the interface labels free within its *single* specified orbit,
    # so we can symmetry-break on witness profiles. For P3 the two
    # degree-two vertices must be adjacent; otherwise matching number is 2.
    eq([A[i,j] for i in X for j in Y],t)
    flags={}
    for side,vs,n in [(0,X,nr),(1,Y,nc)]:
        ff=[]
        for v in vs:
            d=[A[v,j] for j in Y] if side==0 else [A[i,v] for i in X]
            ub(d,1+bool(n))
            if n:
                f=p.id(); ff.append(f); flags[side,v]=f
                lb(d,2,[-f]); ub(d,1,[f])
        if n: eq(ff,n)
    if nr and nc:
        for i in X:
            for j in Y: F.append([-flags[0,i],-flags[1,j],A[i,j]])

    # Choose the charge c=|R|-1 for each present heavy arc. Its opposite
    # charge is 9-c. Both lie in [2,7] by the leaf and disjointness bounds.
    # In particular the row/column profile is a multiset of integers >=2
    # whose sum is at most 8, not a choice of heavy neighbors.
    Q,L,R={},{},{}
    for e in E:
        u,v=e
        av=A[e]
        W=tuple(w for w in V if w not in e)
        qq={c:p.id() for c in range(2,8)}
        F.append([-av,*qq.values()])
        for a in qq.values(): F.append([-a,av])
        for a,b in combinations(qq.values(),2): F.append([-a,-b])
        for c,b in qq.items(): Q[0,e,c]=Q[1,e,9-c]=b
        l,r,s=({w:p.id() for w in W} for _ in range(3))
        for w in W:
            a,b,c=l[w],r[w],s[w]
            F.extend([[-av,a,b,c],[-a,-b],[-a,-c],[-b,-c],[-a,av],[-b,av],[-c,av]])
        ub(list(s.values()),2)
        for w in W: F.append([-av]+[s[a] for a in W if a!=w])
        L[e],R[e]=dict(l),dict(r)
        L[e][u]=R[e][v]=av
        for i,a in L[e].items():
            for j,b in R[e].items():
                if i!=j and (i,j)!=e: F.append([-a,-b,-A[i,j]])
        for side,vs in [(0,r),(1,l)]:
            with ITotalizer(lits=list(vs.values()),ubound=7,top_id=p.top) as tot:
                p.top=tot.top_id
                F.extend(tot.cnf.clauses)
                for c in range(2,8): F.append([-Q[side,e,c],-tot.rhs[c]])
        # On a three-vertex tail side, every high-outdegree companion
        # must send to all four other vertices of L union S. Dual for R.
        for w in W:
            if w in O:
                F.append([-qq[7],-l[w],A[w,u]])
                for j in W:
                    if j!=w: F.append([-qq[7],-l[w],r[j],A[w,j]])
            if w in I:
                F.append([-qq[2],-r[w],A[v,w]])
                for i in W:
                    if i!=w: F.append([-qq[2],-r[w],l[i],A[i,w]])
    types=[a for d in range(5) for a in combinations_with_replacement(range(2,8),d)
           if sum(a)<=8]
    def attop(a):
        if not a: return False
        if len(a)==1: return a[0]>=6+z
        return len(a)<=3-z and sum(a)>=7+z
    if hn==hm: types=[a for a in types if attop(a)]
    types.sort(key=lambda a:(-len(a),tuple(-i for i in reversed(a))))
    T={}
    for side,vs in [(0,O),(1,I)]:
        for v in vs:
            es=[e for e in E if e[side]==v]
            ts=[p.id() for a in types]
            T[side,v]=ts
            one(ts)
            for a,b in zip(types,ts):
                if not attop(a): F.append([-top,-b])
            # Channel all charge multiplicities to the profile. For every
            # threshold k, either at least k incident edges take charge c
            # or at most k-1 do, as determined by the selected profile.
            for c in range(2,8):
                ed=[Q[side,e,c] for e in es]
                counts=[a.count(c) for a in types]
                mc=max(counts)
                for sub in combinations(ed,mc+1): F.append([-a for a in sub])
                for k in range(1,mc+1):
                    bit=p.id()
                    for n,b in zip(counts,ts): F.append([-b,bit if n>=k else -bit])
                    for sub in combinations(ed,k): F.append([bit]+[-a for a in sub])
                    for sub in combinations(ed,len(ed)-k+1): F.append([-bit,*sub])
            for w in V:
                lits=[(R if side==0 else L)[e].get(w) for e in es]
                for a,b in combinations([a for a in lits if a],2): F.append([-a,-b])
            inc=[A[v,w] if side==0 else A[w,v] for w in V if w!=v]
            for load in sorted({sum(a) for a in types}):
                if 12-load>=4+(hm-(y if side==0 else x)-4*z-t): continue
                gate=p.id()
                for a,b in zip(types,ts):
                    if sum(a)==load: F.append([-b,gate])
                ub(inc,12-load,[-gate])
        # First sort by profile within each freely permutable class, then
        # lex-order equal-profile heavy rows/columns. A row-major lex-max
        # heavy matrix realizes both orders at once. z is never permuted.
        sortable=Y if side==0 else X
        for v,w in zip(sortable,sortable[1:]):
            a,b=T[side,v],T[side,w]
            for i in range(len(types)):
                if i: F.append([-a[i],*b[i:]])
            same=p.id()
            for u1,u2 in zip(a,b): F.append([-u1,-u2,same])
            for j in (I if side==0 else O):
                l,r=(A[v,j],A[w,j]) if side==0 else (A[j,v],A[j,w])
                nxt=p.id()
                F.extend([[-same,l,-r],[-same,l,nxt],[-same,-r,nxt]])
                same=nxt

    # At top there are exactly two nontrivial components; each tree has
    # at least two leaves, and the total leaf deficit budget is 5 (or 4).
    leaf,branch,deficit2=[],[],[]
    for ts in T.values():
        for group,pred in [(leaf,lambda a:len(a)==1),(branch,lambda a:len(a)>=3),
                           (deficit2,lambda a:sum(a)<=6)]:
            f=p.id(); group.append(f)
            for a,b in zip(types,ts): F.append([-b,f if pred(a) else -f])
    lb(leaf,4,[-top]); ub(leaf,5-z,[-top]); ub(branch,1-z,[-top])
    ub(deficit2+branch,1-z,[-top])
    return F,A,E,p.top

def reach(rows,live,q):
    seen=todo=1<<q
    while todo:
        b=todo&-todo
        todo^=b
        new=rows[b.bit_length()-1]&live&~seen
        todo|=new; seen|=new
    return seen

def check(F,trace,seconds):
    deadline=monotonic()+seconds
    with Minisat22(bootstrap_with=F) as ck:
        n=0
        for line in trace:
            if line.startswith("d "): continue
            if n%128==0 and monotonic()>deadline: return "CHECK TIMEOUT"
            c=list(map(int,line.split()))
            assert c.pop()==0
            ok,_=ck.propagate(assumptions=[-a for a in c])
            if ok: return f"UNVERIFIED at {n+1}"
            n+=1
            if not c: return f"CHECKED UNSAT {n} RUP additions"
            ck.add_clause(c)
    return "NO EMPTY CLAUSE"

def run(idx,seconds):
    x,y,z,t,nr,nc=patterns[idx]
    F,A,E,nv=build(patterns[idx])
    print(f"P{idx} {representatives[idx]} vars={nv} clauses={len(F)}",flush=True)
    satend=min(start+275,monotonic()+seconds)
    cuts=0
    with Glucose4(bootstrap_with=F,with_proof=True) as sat:
        while monotonic()<satend:
            timer=Timer(max(.001,satend-monotonic()),sat.interrupt); timer.start()
            try: status=sat.solve_limited(expect_interrupt=True)
            finally: timer.cancel(); timer.join(); sat.clear_interrupt()
            if status is None: break
            if not status:
                trace=sat.get_proof() or []
                if not trace or trace[-1].strip()!="0": trace.append("0")
                proof=("\n".join(trace)+"\n").encode()
                dimacs=(f"p cnf {nv} {len(F)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in F)).encode()
                fc,fp=wd/f"p{idx}.cnf",wd/f"p{idx}.drup"
                fc.write_bytes(dimacs); fp.write_bytes(proof)
                budget=min(32,start+287-monotonic())
                verdict="CHECK TIMEOUT"
                if budget>0:
                    if shutil.which("drat-trim"):
                        try:
                            result=subprocess.run(["drat-trim",str(fc),str(fp)],capture_output=True,timeout=budget)
                            verdict="CHECKED UNSAT drat-trim" if b"s VERIFIED" in result.stdout and result.returncode==0 else "CHECK FAILED"
                        except subprocess.TimeoutExpired: pass
                    else: verdict=check(F,trace,budget)
                print(f"P{idx} {verdict} cuts={cuts} cnf={sha256(dimacs).hexdigest()} "
                      f"proof={sha256(proof).hexdigest()} bytes={len(proof)}",flush=True)
                if len(proof)<5000:
                    print("proof_xz85",base64.b85encode(lzma.compress(proof)).decode(),flush=True)
                return
            model={p for p in sat.get_model() if p>0}
            rows,back=[0]*13,[0]*13
            for (i,j),a in A.items():
                if a in model: rows[i]|=1<<j; back[j]|=1<<i
            checks,bad=[],set()
            for S,sm in deletions:
                live=ALL^sm; q=(live&-live).bit_length()-1
                f,b=reach(rows,live,q),reach(back,live,q)
                checks.append((S,f,b))
                if f!=live: bad.add((f,live^f))
                if b!=live: bad.add((live^b,b))
            if bad:
                for l,r in sorted(bad):
                    c=[a for (i,j),a in A.items() if l>>i&1 and r>>j&1]
                    assert c and model.isdisjoint(c)
                    F.append(c); sat.add_clause(c); cuts+=1
                continue
            deg=[(b.bit_count(),a.bit_count()) for a,b in zip(rows,back)]
            assert all((o==3)==(i<x) and (d==3)==(x<=i<x+y) and min(d,o)>=3
                       for i,(d,o) in enumerate(deg))
            cert=[]
            for u,v in E:
                if not rows[u]>>v&1: continue
                rr=rows.copy(); rr[u]^=1<<v
                for S,sm in deletions:
                    if len(S)!=2 or u in S or v in S: continue
                    l=reach(rr,ALL^sm,u); r=ALL^sm^l
                    if not r>>v&1: continue
                    assert [(i,j) for i in V if l>>i&1 for j in V if r>>j&1 and rows[i]>>j&1]==[(u,v)]
                    cert.append((u,v,l,sm,r)); break
                else: raise AssertionError(("removable",u,v))
            print("COUNTEREXAMPLE",json.dumps([rows,deg,checks,cert]),flush=True)
            return True
        print(f"P{idx} SOLVE TIMEOUT cuts={cuts}; not excluded",flush=True)

print("path",wd,"drat-trim",shutil.which("drat-trim"),flush=True)
for idx in (6,2,3,5,1,4,0):
    if monotonic()-start>273:
        print(f"P{idx} NOT STARTED",flush=True)
    elif run(idx,38 if idx==1 else 28): break
```
