```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Cadical195
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start = monotonic()
deadline = start + 258
P = (0,9,1,8,2,7,3,6,4,5)
paths = (P, tuple(9-i for i in P))

# Finish the unresolved (8,8) case from the last run. Its only live
# exception counts were (3,3). Each triple sits in gap 4 of the K8
# it misses. Regenerate the surviving base rather than guessing it.
def bases():
    for k in range(9):
        w = 'H'*k + 'a' + 'KKKKXXXKKKK' + 'b' + 'H'*(8-k)
        slots = [j for j in range(len(w)+1) if w[:j].count('H') == 4]
        from itertools import combinations_with_replacement
        for js in combinations_with_replacement(slots,3):
            c = Counter(js)
            yield ''.join('Y'*c[i]+x for i,x in enumerate(w+' '))[:-1]

def fixed_sat(n):
    s = Cadical195()
    e = {xy:i for i,xy in enumerate(combinations(range(n),2),1)}
    p = IDPool(start_from=len(e)+1)
    W = {(i,j):p.id() for i,j in e if j-i>=2}
    for i,k,j in combinations(range(n),3):
        s.add_clause([-e[i,k],-e[k,j],W[i,j]])
        if k-i>=2 and j-k>=2:
            s.add_clause([-W[i,k],-W[k,j],-e[i,j]])
    L,R = {},{}
    for w in range(1,n):
        for i in range(n-w):
            j=i+w
            for d,opp,left in ((L,R,True),(R,L,False)):
                old=(i,j-1) if left else (i+1,j)
                flip=(i+1,j) if left else (i,j-1)
                for k in range(2,min(10,w+1)+1):
                    rhs=[] if k==10 else [p.id()]
                    if rhs: d[i,j,k]=rhs[0]
                    if (*old,k) in d: s.add_clause([-d[*old,k],*rhs])
                    if k==2: s.add_clause([e[i,j],*rhs])
                    elif (*flip,k-1) in opp:
                        s.add_clause([e[i,j],-opp[*flip,k-1],*rhs])
    return s,e,p

s,e,p = fixed_sat(24)
basepool = sorted({min(t,t[::-1].translate(str.maketrans('ab','ba'))) for t in bases()})
live = []
for t in basepool:
    a,b=t.index('a'),t.index('b')
    g=p.id(); ass=[g,e[a,b]]
    for (i,j),v in e.items():
        h,k=t[i],t[j]
        if h==k and h in 'KH' or {h,k} in ({'K','X'},{'H','Y'}):
            ass.append(-v)
        elif h==k and h in 'XY' or ({h,k}&set('ab') and {h,k}&set('KH')):
            ass.append(v)
    for x,h in enumerate(t):
        if h in 'XY':
            s.add_clause([-g,-e[min(x,a),max(x,a)],-e[min(x,b),max(x,b)]])
    if s.solve(assumptions=ass): live.append(t)
    s.add_clause([-g])
s.delete()
print("canonical (3,3) bases",len(basepool),"live",live,flush=True)
assert len(live)==1
base=live[0]

def certificate(B):
    n=len(B)
    @lru_cache(None)
    def f(i,j,low,k):
        if k==0: return 1
        if j-i<=k: return 0
        if low:
            return sum(f(i,h,False,k-1) for h in range(i+1,j) if not B[i,h])
        return sum(f(h,j,True,k-1) for h in range(i+1,j) if not B[h,j])
    A=np.triu(B.astype(np.int64),1)
    return tuple(sum(f(i,j,side,8) for i,j in combinations(range(n),2) if not B[i,j])
                 for side in (False,True))+(int(((A@A@A@A)*A).sum()),)

# A single symbolic-order instance represents EVERY interleaving of
# three chains: the base, the A vertices, and the B vertices. The
# comparisons across chains are SAT variables with transitivity.
# No rotation, ordering of A versus B, or choice of gaps is imposed.
class Interleave:
    def __init__(self,t,nA,nB):
        self.t=t
        n=self.n=len(t)+nA+nB
        V=range(n); self.a=a=t.index('a'); self.b=b=t.index('b')
        text=t+'A'*nA+'B'*nB
        by={h:[i for i,c in enumerate(text) if c==h] for h in 'KHXYAB'}
        self.by=by
        self.s=s=Cadical195(); p=IDPool()
        T=self.T=p.id(); s.add_clause([T])
        def cl(*xs):
            if T not in xs: s.add_clause([v for v in xs if v!=-T])
        def trigger(terms):
            # Return a literal implied when any conjunction is true.
            # These auxiliaries are used only as antecedents.
            terms=[tuple(v for v in c if v!=T) for c in terms if -T not in c]
            if not terms: return -T
            if () in terms: return T
            if len(terms)==1 and len(terms[0])==1: return terms[0][0]
            z=p.id()
            for c in terms: cl(*[-v for v in c],z)
            return z

        edges=list(combinations(V,2))
        O=self.O=[[-T]*n for _ in V]
        E=self.E=[[-T]*n for _ in V]
        for x,y in edges:
            h,k=text[x],text[y]
            ordered=y<len(t) or h==k and h in 'AB'
            v=T if ordered else p.id()
            O[x][y],O[y][x]=v,-v
            if (h==k and h in 'KHAB' or
                {h,k} in ({'K','X'},{'H','Y'},{'a','A'},{'b','B'})):
                v=-T
            elif (h==k and h in 'XY' or {h,k}=={'a','b'} or
                  {h,k}&set('ab') and {h,k}&set('KH')):
                v=T
            else: v=p.id()
            E[x][y]=E[y][x]=v
        for x,y,z in combinations(V,3):
            cl(-O[x][y],-O[y][z],O[x][z])
            cl(O[x][y],O[y][z],-O[x][z])
        for x in by['X']+by['Y']: cl(-E[a][x],-E[b][x])
        for x in V:
            xs=[E[x][y] for y in V if y!=x]
            certain=xs.count(T)
            ls=[v for v in xs if abs(v)!=T]
            # In a partial projection missing B's are the ONLY missing
            # potential blue neighbors of a; missing A's similarly for b.
            lo=(25-(8-nB) if x==a else 25-(8-nA) if x==b else 0)-certain
            hi=27-certain
            if lo>len(ls) or hi<0: cl()
            elif lo>0:
                s.append_formula(CardEnc.atleast(ls,bound=lo,vpool=p,
                                                  encoding=EncType.seqcounter).clauses)
            if 0<=hi<len(ls):
                s.append_formula(CardEnc.atmost(ls,bound=hi,vpool=p,
                                                 encoding=EncType.seqcounter).clauses)

        def atgap(x,chain,j):
            return (([O[chain[j-1]][x]] if j else [])+
                    ([O[x][chain[j]]] if j<len(chain) else []))
        def leaf(K,z,j,cond):
            q=K[:j]+[z]+K[j:]
            for path in paths:
                es=[E[q[x]][q[y]] for x,y in zip(path,path[1:]) if z in (q[x],q[y])]
                cl(*[-v for v in cond],*es)

        # Each exception makes another RED NINE-clique with the K8
        # it misses. Use all six of these cliques, not just K and H.
        n0=len(t); fixed=list(range(n0))
        K9=[sorted(by[h]+[x]) for h,z in (('K','X'),('H','Y')) for x in by[z]]
        for K in K9:
            for z in fixed:
                if z not in K: leaf(K,z,sum(x<z for x in K),[])
        for typ in 'AB':
            for x in by[typ]:
                cl(*[E[x][h] for h in by['K']])
                cl(*[E[x][h] for h in by['H']])
                for j in range(n0+1):
                    gate=trigger([atgap(x,fixed,j)])
                    inside=a<j<=b
                    own=by['K' if inside else 'H']
                    # Double base ranks to place x strictly between
                    # two successive base vertices, including at the ends.
                    pivot=a if inside else b
                    rank=lambda v:(v-2*pivot)%(2*(n0+1))
                    later=(typ=='A')==inside
                    ok=[h for h in own if (rank(2*h)>rank(2*j-1))==later]
                    for h in own:
                        if h not in ok: cl(-gate,-E[x][h])
                    cl(-gate,*[E[x][h] for h in ok])
                    for K in K9: leaf(K,x,sum(h<j for h in K),[gate])
            G=by[typ]; w=a if typ=='A' else b
            if len(G)==8:
                for i in range(9):
                    K=G[:i]+[w]+G[i:]
                    gate=trigger([atgap(w,G,i)])
                    for z in V:
                        if z in K: continue
                        for j in range(10):
                            cond=[gate]+atgap(z,K,j)
                            if -T not in cond: leaf(K,z,j,cond)

        # Forward blue edges and two-step paths in the variable linear
        # order. Two consecutive two-step paths plus their closing edge
        # are exactly a monotone C5.
        F=[[trigger([(O[i][j],E[i][j])]) if i!=j else -T for j in V] for i in V]
        W=[[-T]*n for _ in V]
        for i in V:
            for j in V:
                if i!=j and O[i][j]!=-T:
                    W[i][j]=trigger([(F[i][k],F[k][j]) for k in V if k not in (i,j)])
        for k in V:
            for i in V:
                if W[i][k]==-T: continue
                for j in V:
                    if j!=i and W[k][j]!=-T: cl(-W[i][k],-W[k][j],-E[i][j])

        # r[i,j,k]: at least k red edges in an inward alternating
        # path beginning i->j. The next endpoint must be BETWEEN i,j.
        # Rank 9 is false in both directed orientations of every edge.
        R={}
        for i in V:
            for j in V:
                if i!=j and E[i][j]!=T:
                    row=R[i,j]=[None,-E[i][j]]+[p.id() for _ in range(7)]+[-T]
                    for k in range(2,9): cl(-row[k],row[k-1])
        for x,z in edges:
            if (x,z) not in R: continue
            for y in V:
                if y in (x,z) or ((z,y) not in R and (x,y) not in R): continue
                gate=trigger([(-E[x][z],O[x][y],O[y][z]),
                              (-E[x][z],O[z][y],O[y][x])])
                if gate==-T: continue
                for i,j in ((x,z),(z,x)):
                    if (j,y) not in R: continue
                    src,dst=R[j,y],R[i,j]
                    for k in range(1,9): cl(-gate,-src[k],dst[k+1])

    def runass(self,typ,r):
        G=self.by[typ]; out=[]
        for w,k in zip((self.a,self.b),r):
            if k: out.append(self.O[G[k-1]][w])
            if k<len(G): out.append(self.O[w][G[k]])
        return out

    def solve(self,ass,budget):
        self.s.conf_budget(budget)
        ans=self.s.solve_limited(assumptions=ass)
        if ans:
            model=set(self.s.get_model())
            order=sorted(range(self.n),key=lambda j:sum(self.O[i][j] in model
                                                        for i in range(self.n) if i!=j))
            assert all(self.O[x][y] in model for x,y in combinations(order,2))
            B=np.array([[x!=y and self.E[x][y] in model for y in order] for x in order])
            counts=certificate(B)
            assert counts==(0,0,0)
            if self.n==40:
                print("WITNESS (8,8) anchor positions",order.index(self.a),order.index(self.b),
                      "full symmetric blue row masks, bit j = edge to j:",
                      [sum(1<<j for j in range(40) if B[i,j]) for i in range(40)],
                      "certificate",counts,flush=True)
                raise SystemExit
        return ans

runs=[(l,k) for k in range(9) for l in range(k+1)]
status={typ:{r:None for r in runs} for typ in 'AB'}
for typ in 'AB':
    o=Interleave(base,8 if typ=='A' else 0,8 if typ=='B' else 0)
    stop=min(deadline,monotonic()+70)
    for budget in (150,650,2400,8000):
        for r in runs:
            if monotonic()>stop: break
            if status[typ][r] is None: status[typ][r]=o.solve(o.runass(typ,r),budget)
        if monotonic()>stop or all(z is not None for z in status[typ].values()): break
    o.s.delete()
    print("single good clique",typ,"(before a,before b) census",
          dict(Counter(str(z) for z in status[typ].values())),
          "SAT", [r for r,z in status[typ].items() if z is True],
          "UNKNOWN",[r for r,z in status[typ].items() if z is None],
          "elapsed",round(monotonic()-start,1),flush=True)

rep=lambda u,v:min((u,v),(39-v,39-u))
def pos(r,q): return rep(base.index('a')+r[0]+q[0],base.index('b')+r[1]+q[1])
todo={(r,q) for r in runs for q in runs if status['A'][r] is not False
      and status['B'][q] is not False}
print("surviving run-count pairs",len(todo),"anchor representatives",
      len({pos(r,q) for r,q in todo}),flush=True)
stats=Counter()
if todo and monotonic()<deadline-3:
    o=Interleave(base,8,8)
    for typ in 'AB':
        for r,z in status[typ].items():
            if z is False: o.s.add_clause([-v for v in o.runass(typ,r)])
    root=o.solve([],1100)
    if root is False: todo.clear()
    else:
        for budget in (180,750,2500,10000):
            for r,q in sorted(todo,key=lambda t:(pos(*t),t)):
                if monotonic()>deadline: break
                ass=o.runass('A',r)+o.runass('B',q)
                z=o.solve(ass,budget)
                if z is False:
                    core=o.s.get_core() or []
                    o.s.add_clause([-x for x in core])
                    todo.remove((r,q))
                stats[str(z)]+=1
            if monotonic()>deadline or not todo: break
    o.s.delete()
left=sorted({pos(r,q) for r,q in todo})
print("(8,8) exact exclusions",236-len(left),"of 236; unresolved",len(left),
      "full restricted queries",dict(stats),"remaining positions",left,
      "elapsed",round(monotonic()-start,1),flush=True)
```
