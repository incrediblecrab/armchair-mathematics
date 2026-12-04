```python
from pathlib import Path
import tempfile, sys, shutil

work = Path(tempfile.mkdtemp(prefix="mc6ap6_", dir=".")).resolve()
print("work", work, "drat-trim", shutil.which("drat-trim"), flush=True)
src = r'''
from itertools import combinations
from threading import Timer
from pathlib import Path
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver

N = 28
V = range(N)
pairs = list(combinations(V, 2))

class CNF:
    def __init__(self):
        self.n = 1
        self.f = [[1]]
    def var(self):
        self.n += 1
        return self.n
    def add(self, *xs):
        if 1 in xs: return
        c = list(dict.fromkeys(x for x in xs if x != -1))
        if not any(-x in c for x in c): self.f.append(c)
    def either(self, a, b):
        if a == 1 or b == 1 or a == -b: return 1
        if a == -1 or a == b: return b
        if b == -1: return a
        z = self.var()
        self.add(-a,z); self.add(-b,z); self.add(a,b,-z)
        return z
    def both(self, a, b): return -self.either(-a,-b)
    def counts(self, xs, k):
        a = [1] + [-1]*k
        for x in xs:
            a = [1] + [self.either(a[j],self.both(x,a[j-1])) for j in range(1,k+1)]
            yield a
    def atmost(self,xs,k):
        xs = list(xs)
        if k >= len(xs): return
        if not k:
            for x in xs: self.add(-x)
        else:
            for row in self.counts(xs,k+1): pass
            self.add(-row[-1])

def arc(u,v):
    return [(u+s)%N for s in range(1,(v-u)%N)]

def build(m, allranks=True):
    C = CNF()
    add, new = C.add, C.var
    e = {p:new() for p in pairs}
    def B(i,j): return e[min(i,j),max(i,j)] if i!=j else -1
    deficit, excess = 102-m, 2*m-196

    # At least 7 blue neighbours; cap the sum of all positive degree excesses.
    high, excessbits = [], []
    for i in V:
        for ds in C.counts([B(i,j) for j in V if i!=j],8+excess): pass
        add(ds[7]); add(-ds[8+excess])
        high.append(ds[8]); excessbits.extend(ds[8:8+excess])
    C.atmost(excessbits,excess)

    # Exact blue left-start DP, threshold states. R>=6 is NOT forbidden.
    L,R = {},{}
    for i in V: L[i,i] = R[i,i] = [1,1]+[-1]*5
    for d in range(1,N):
        for i in range(N-d):
            j=i+d
            L[i,j]=[1,1]+[C.either(L[i,j-1][s],C.both(B(i,j),R[i+1,j][s-1])) for s in range(2,7)]
            R[i,j]=[1,1]+[C.either(R[i+1,j][s],C.both(B(i,j),L[i,j-1][s-1])) for s in range(2,6)]+[-1]
        # R>=5 suffices for computing L>=6.
    for i in V: add(-L[i,N-1][6])

    # Exact m via four peels: every occupied line loses exactly one edge.
    alive=e.copy()
    missing=[]
    for t in range(4):
        nxt={}
        for v in V:
            line=([(u,v) for u in range(v)] if t%2==0 else
                  [(v,u) for u in range(N-1,v,-1)])
            seen=-1
            for p in line:
                nxt[p]=C.both(alive[p],seen)
                seen=C.either(seen,alive[p])
            if seen!=-1: missing.append(-seen)
        alive=nxt
    assert len(missing)==102
    for x in alive.values(): add(-x)
    C.atmost(missing,deficit)
    # This gives m_blue >= m; the degree excess cap gives m_blue <= m.

    # A monotone red hexagon is exactly two opposed clockwise 3-edge paths.
    p2={(u,v):new() for u in V for v in V if u!=v}
    p3={p:new() for p in p2}
    for u,v in p2:
        for x in arc(u,v):
            add(B(u,x),B(x,v),p2[u,v])
            add(-p2[u,x],B(x,v),p3[u,v])
    for u,v in pairs:
        add(-p3[u,v],-p3[v,u])
        # If u is tight, its 20 red neighbours, clockwise after u, avoid
        # red MP5. Insert its blue neighbour v into that list. A list of
        # 21 has red MP5 or blue K6 by longest-path ranks. The MP5 must
        # use v as an endpoint. If v has a red neighbour in that list on
        # EACH side, extend at v and take five with both ends red to u.
        for w in (u,v):
            add(high[w],-B(u,v),-p2[u,v],-p2[v,u])

    # Existential anchors. Choose the lexicographically first permissible
    # tight red triangle by greedy choice; each choice discards at most 8.
    A=[]; pref=[]; adj=[]
    for r in range(3):
        a=[new() for i in V]; A.append(a)
        pp=[]; last=-1
        for x in a:
            add(-last,-x); last=C.either(last,x); pp.append(last)
        add(last); pref.append(pp)
        nb=[new() for i in V]; adj.append(nb)
        for i in V:
            for j in V:
                add(-a[j],-nb[i],B(i,j)); add(-a[j],nb[i],-B(i,j))
            prev=(pref[r-1][i-1] if i else -1) if r else 1
            eligible=[prev,-high[i]]+[-adj[s][i] for s in range(r)]
            for lit in eligible: add(-a[i],lit)
            add(*[-lit for lit in eligible],pp[i])

    # In each anchor gap, rank its common red neighbours in {1,2}.
    # The largest used ranks across the three gaps must sum to at most 2.
    heights=[]
    for r in range(3):
        s=(r+1)%3
        h1,h2=new(),new(); heights += [h1,h2]; add(-h2,h1)
        if r<2:
            stream=[(i,C.both(pref[r][i-1] if i else -1,-pref[s][i])) for i in V]
        else:
            stream=([(i,pref[2][i-1] if i else -1) for i in V]+
                    [(i,-pref[0][i]) for i in V])
        entries=[]
        for i,inside in stream:
            common=C.both(inside,C.both(-adj[r][i],-adj[s][i]))
            second=new()
            add(-common,h1); add(-second,h2)
            for j,cj,sj in entries:
                if i!=j:
                    add(-cj,-common,B(i,j),-sj)
                    add(-cj,-common,B(i,j),second)
            entries.append((i,common,second))
    C.atmost(heights,2)

    # Red-neighbour rank classes. Each class is a blue clique, size <=5.
    # At a tight vertex all four have size 5; a prefix then has at least
    # as many of rank r as of r+1 (otherwise there is a blue 6-clique).
    for v in V:
        active=1 if allranks else C.either(A[0][v],C.either(A[1][v],A[2][v]))
        order=arc(v,v) if False else [(v+t)%N for t in range(1,N)]
        rr={x:[new() for _ in range(4)] for x in order}
        for x in order:
            add(-active,B(v,x),*rr[x])
            for z in rr[x]: add(-z,-B(v,x)); add(-z,active)
            for a,b in combinations(rr[x],2): add(-a,-b)
        for x,y in combinations(order,2):
            for r,z in enumerate(rr[x]):
                add(-z,B(x,y),B(v,y),*rr[y][r+1:])
        lastrows=None
        for r in range(4):
            rows=list(C.counts([rr[x][r] for x in order],6))
            add(-rows[-1][6]); add(-active,high[v],rows[-1][5])
            if lastrows is not None:
                for a,b in zip(lastrows,rows):
                    for j in range(1,6): add(high[v],-b[j],a[j])
            lastrows=rows
    return C,e

def score(e,pos):
    blue={ij for ij,x in e.items() if x in pos}
    redcount=bluecount=0
    for a,b,c,d,f,g in combinations(V,6):
        redcount+=all(p not in blue for p in ((a,b),(b,c),(c,d),(d,f),(f,g),(a,g)))
        bluecount+=all(p in blue for p in ((a,g),(b,g),(b,f),(c,f),(c,d)))
    return sorted(blue),redcount,bluecount

def rup(f,proof):
    used=0; empty=False
    with Solver(name='m22',bootstrap_with=f) as ck:
        for raw in proof:
            if raw.startswith('d'): continue
            c=list(map(int,raw.split()))
            assert c.pop()==0
            ok,_=ck.propagate(assumptions=[-x for x in c])
            if ok: raise ValueError(('non-RUP',used,c))
            ck.add_clause(c); used+=1
            if not c: empty=True; break
        if not empty:
            ok,_=ck.propagate()
            if ok: raise ValueError('no final conflict')
    return used

def run(m,seconds=28,allranks=True):
    start=monotonic()
    C,e=build(m,allranks)
    print("instance",m,C.n,len(C.f),flush=True)
    with Solver(name='g4',bootstrap_with=C.f,with_proof=True) as S:
        alarm=Timer(seconds,S.interrupt); alarm.start()
        try: answer=S.solve_limited(expect_interrupt=True)
        finally: alarm.cancel(); alarm.join()
        print("search",m,answer,S.accum_stats(),round(monotonic()-start,2),flush=True)
        if answer:
            blue,rc,bc=score(e,set(S.get_model()))
            print("SAT",m,"zero-based blue edges",blue,"six-subset counts",rc,bc,flush=True)
            assert len(blue)==m and (rc,bc)==(0,0)
        elif answer is False:
            proof=S.get_proof() or []
            data=('\n'.join(proof)+'\n').encode()
            (Path(__file__).parent/f'{m}.drup').write_bytes(data)
            print("checked",m,rup(C.f,proof),"RUP additions; SHA256",sha256(data).hexdigest(),flush=True)
    return answer
'''
(work/"model.py").write_text(src)
sys.path.insert(0,str(work))
import model
for m in range(102,97,-1):
    if model.run(m) is True:
        break
```
