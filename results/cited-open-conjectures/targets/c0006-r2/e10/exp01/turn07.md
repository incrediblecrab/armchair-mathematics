```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

end = monotonic() + 278
V = range(1,29)
zig = (0,8,1,7,2,6,3,5,4)
pairs = [tuple(sorted(t)) for t in zip(zig,zig[1:])]
good = {9:{w for w in range(512)
           if any(not (w>>a&1) and w>>b&1 for a,b in pairs)}}
for d in range(10,17):
    good[d] = {w for w in range(1<<d)
               if all((w % (1<<i) | ((w>>(i+1))<<i)) in good[d-1]
                      for i in range(d))}

def instance(q,tail):
    R = tuple(range(1,q)) + tuple(tail)
    e = {ab:i for i,ab in enumerate(combinations(V,2),1)}
    top = T = len(e)+1
    cl = [[T]]
    def var():
        nonlocal top
        top += 1
        return top
    def add(*ls):
        if T not in ls and not any(-a in ls for a in ls):
            cl.append(list(dict.fromkeys(x for x in ls if x!=-T)))
    def gate(a,b,c):
        if a==T: return T
        if -T in (b,c) or b==-c: return a
        if b==T: b,c=c,b
        if c==T or b==c:
            if a==-T or a==b: return b
            if a==-b: return T
        x=var()
        add(-a,x); add(-b,-c,x); add(-x,a,b); add(-x,a,c)
        return x
    def cap(xs,k):
        nonlocal top
        k -= xs.count(T)
        xs = [x for x in xs if abs(x)!=T]
        if k<0: add(); return
        if k>=len(xs): return
        enc=CardEnc.atmost(lits=xs,bound=k,top_id=top,encoding=EncType.seqcounter)
        top=max(top,enc.nv); cl.extend(enc.clauses)
    E=e.copy(); E[1,2]=-T; add(-e[1,2])
    for i in range(1,28):
        E[i,28]=T if i in R else -T
        add(e[i,28] if i in R else -e[i,28])
    I={ab:var() for ab in combinations(V,2)}
    for a,b,c in combinations(V,3):
        ab,bc,ac=E[a,b],E[b,c],E[a,c]
        add(-ab,-bc,I[a,c]); add(-ac,-bc,-I[a,b]); add(-ab,-ac,-I[b,c])
    @lru_cache(None)
    def D(left,k,i,j):
        if j-i+1<k: return -T
        if k==1: return T
        if left: return gate(D(True,k,i,j-1),-E[i,j],D(False,k-1,i+1,j))
        return gate(D(False,k,i+1,j),-E[i,j],D(True,k-1,i,j-1))
    for i in range(max(q+1,3),28):
        h=D(True,7,i,27)
        add(h if i in R else -h)
    # Check every AP9 by its maximum j and its second-smallest vertex i.
    # This includes the suffix test and is redundant with the extension
    # clauses whenever one or both of 1,2 participate.
    for j in range(9,29):
        earlier=-E[1,j]
        for i in range(2,j-6):
            add(-earlier,-D(True,7,i,j-1),E[i,j])
            earlier=gate(earlier,-E[i,j],T)
    seen=-T; hs=[]
    for j in range(3,29):
        x,y=E[1,j],E[2,j]
        h6,h8=D(False,6,3,j),D(False,8,3,j)
        if h6!=-T: hs.append(h6)
        add(-h8,x); add(-h8,y); add(-seen,x,y)
        if j<28: add(-x,h8,seen); add(-y,h6,seen); add(-x,-y,h8)
        seen=gate(seen,h6,-y)
    add(seen)
    cap([-h for h in hs],len(hs)-9)
    # The non-starts in the core induce an AP7-free graph. Every vertex
    # there has at most six red neighbours in each of its two blue cliques.
    # Apply this on the known non-starts without guessing any extra bits.
    Y=[i for i in range(q+1,28) if i not in R]
    for v,U,k in ([(v,list(V),8) for v in (1,2,28)] +
                  [(v,Y,6) for v in Y if len(Y)>=14]):
        A=[]; B=[]
        for u in U:
            if u==v: continue
            ab=min(u,v),max(u,v); r=E[ab]
            sink=I[ab] if v<u else -I[ab]
            A.append(gate(-T,r,sink)); B.append(gate(-T,r,-sink))
        cap(A,k); cap(B,k)
    bits=[-I[u,28] for u in R]
    nodes={}
    def bdd(i,ws):
        if not ws: return -T
        if len(ws)==1<<(len(bits)-i): return T
        lo=bdd(i+1,[w>>1 for w in ws if not w&1])
        hi=bdd(i+1,[w>>1 for w in ws if w&1])
        if lo==hi: return lo
        key=i,lo,hi
        if key not in nodes:
            z=nodes[key]=var(); b=bits[i]
            add(-z,b,lo); add(-z,-b,hi); add(z,b,-lo); add(z,-b,-hi)
        return nodes[key]
    add(bdd(0,sorted(good[len(R)])))
    D.cache_clear()
    return cl,top,e

def verify(cl,proof,deadline):
    k=0
    with Solver(name='m22',bootstrap_with=cl) as v:
        for line in proof+['0']:
            if line.startswith('d '): continue
            a=list(map(int,line.split()))
            assert a.pop()==0
            ok,_=v.propagate(assumptions=[-lit for lit in a])
            if ok: return "NOT-RUP",k
            k+=1
            if not a: return "CHECKED-EMPTY",k
            v.add_clause(a)
            if k%1024==0 and monotonic()>deadline: return "CHECK-TIMEOUT",k

def cert(e,model):
    pos=set(model); r={ab:x in pos for ab,x in e.items()}
    mc=sum(r[a,b] and r[b,c] and r[c,d] and r[a,d] for a,b,c,d in combinations(V,4))
    ap=sum(not(r[a,i] or r[b,i] or r[b,h] or r[c,h] or r[c,g] or r[d,g] or r[d,f] or r[e,f])
           for a,b,c,d,e,f,g,h,i in combinations(V,9))
    rows=[sum(r[i,j]<<(j-i-1) for j in range(i+1,29)) for i in V]
    print("ROWS"," ".join(f"{z:x}" for z in rows),"red,MC4,AP9",sum(r.values()),mc,ap,flush=True)
    assert mc==ap==0

for q,tail,solve_s,check_s in [(14,(),48,67),(13,(21,),12,18),(13,(20,),12,20),
                                (13,(19,),14,22),(13,(18,),16,26),
                                (13,(14,),19,30),(13,(15,),19,30),(13,(),60,85)]:
    if monotonic()>end-9: break
    cl,top,e=instance(q,tail)
    with Solver(name="g4",bootstrap_with=cl,with_proof=True) as s:
        timer=Timer(max(1,min(solve_s,end-monotonic()-5)),s.interrupt);timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel();timer.join();s.clear_interrupt()
        print("q,tail",q,tail,{True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans:
            cert(e,s.get_model()); break
        if ans is False:
            pr=s.get_proof()
            chk=verify(cl,pr,min(end,monotonic()+check_s))
            cnf=sha256(f"p cnf {top} {len(cl)}\n".encode())
            for c in cl: cnf.update((" ".join(map(str,c))+" 0\n").encode())
            ph=sha256()
            for line in pr: ph.update((line+"\n").encode())
            print("audit",chk,"CNF",cnf.hexdigest(),"proof",ph.hexdigest(),flush=True)
            del pr
```
