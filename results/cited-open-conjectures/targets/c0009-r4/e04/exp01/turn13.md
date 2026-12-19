```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType, ITotalizer

start = monotonic()
deadline = start + 255
P = (0,9,1,8,2,7,3,6,4,5)
paths = (P, tuple(9-i for i in P))

# All one-arc c=18 branches, with ANY number of holes. Keep the 18
# common vertices, both anchors, six a-only and six b-only neighbors.
# The other eight vertices can be anywhere. At a the cyclic neighborhood
# levels are S=0,T=1,b=2; the nine S and nine T saturate their levels,
# so ALL a-only vertices are level 2. Similarly at b the levels are
# a=0,S=1,T=2, with all b-only vertices at level 0. For a projection
# keeping only one exclusive type, filling all level-increasing forward
# edges is exact: it cannot create a forward P4 in the neighborhood or
# a monotone C5. This eliminates the edge variables in both marginals.
words=[]
for ss in combinations(range(18),9):
    if all(x<=2*i for i,x in enumerate(ss)):
        w=np.zeros(18,bool); w[list(ss)]=True
        words.append(w)
words=np.array(words)
assert len(words)==4862

@lru_cache(None)
def good(k):
    ix=np.r_[np.arange(k,18),np.arange(k)]
    ids=[]
    for lo in range(0,len(words),256):
        a=words[lo:lo+256]
        u=np.triu(a[:,:,None]&~a[:,None,:],1)
        r=np.triu(~(u|u.transpose(0,2,1))[:,ix][:,:,ix],1)
        L=R=np.broadcast_to(np.triu(np.ones((18,18),bool)),r.shape)
        for _ in range(9):
            c,d=np.zeros_like(r),np.zeros_like(r)
            c[:,:-1]=R[:,1:]; d[:,:,1:]=L[:,:,:-1]
            L=np.logical_or.accumulate(r&c,axis=2)
            R=np.logical_or.accumulate((r&d)[:,::-1],axis=1)[:,::-1]
        ids.extend((lo+np.flatnonzero(~(L|R).any(axis=(1,2)))).tolist())
    return ids

def baseword(w,k):
    # k=-1: occupied arc is inside. Otherwise k common vertices
    # occur AFTER the higher anchor in absolute order (k=0..18).
    c=''.join('S' if b else 'T' for b in w)
    return 'a'+c+'b' if k<0 else c[k:]+'ba'+c[:k]

class Screen:
    def __init__(self,t):
        self.t=t
        self.s=s=Minisat22()
        self.p=p=IDPool()
        self.lits={}
        self.rhs=[]
        self.stat=Counter()
        self.memo={}
        self.a=a=t.index('a'); self.b=b=t.index('b')
        # A slot is a linear gap of the base, never a cyclic quotient.
        i,j=sorted((a,b))
        runs=[[],[],[]]
        for typ in 'AB':
            group=[]
            for g in range(21):
                q=((g,typ),)
                if self.bad(q):
                    self.stat['singleton-forbidden']+=1
                    continue
                xs=self.lits[g,typ]=[p.id() for _ in range(6)]
                for x,y in zip(xs,xs[1:]): s.add_clause([-y,x])
                group.extend(xs); runs[0 if g<=i else 1 if g<=j else 2].extend(xs)
            if len(group)<6: s.add_clause([])
            else:
                s.append_formula(CardEnc.equals(group,bound=6,vpool=p,
                                                encoding=EncType.seqcounter).clauses)
        for xs in runs:
            if xs:
                with ITotalizer(lits=xs,ubound=min(12,len(xs)),top_id=p.top) as it:
                    s.append_formula(it.cnf.clauses)
                    self.rhs.append(list(it.rhs)); p.top=it.top_id
            else: self.rhs.append([])

    def bad(self,q):
        # q is a linear multiset containing at most one TYPE per gap.
        # Return an actual red P10 in the graph of compulsory red
        # edges, recording only its exterior vertices. This cut remains
        # valid if further vertices of either type are interleaved.
        if q in self.memo: return self.memo[q]
        by=Counter(q); lab=[]; origin=[]
        for g in range(21):
            for typ in 'AB':
                for _ in range(by[g,typ]):
                    lab.append(typ); origin.append((g,typ))
            if g<20: lab.append(self.t[g]); origin.append(None)
        n=len(lab); a=lab.index('a'); b=lab.index('b')
        ar=[(x-a)%n for x in range(n)]
        br=[(x-b)%n for x in range(n)]
        def inside(x): return 0<ar[x]<ar[b]
        red=[[False]*n for _ in range(n)]
        for x,y in combinations(range(n),2):
            h,k=lab[x],lab[y]
            if h==k: r=True
            elif h in 'ab' or k in 'ab':
                r={h,k} in ({'a','B'},{'b','A'})
            elif h in 'ST' and k in 'ST':
                s,z=(x,y) if h=='S' else (y,x)
                r=ar[s]>ar[z]
            elif h in 'ST' or k in 'ST':
                c,z=(x,y) if h in 'ST' else (y,x)
                r=not (ar[c]<ar[z] if lab[z]=='A' else br[z]<br[c])
            else:
                A,B=(x,y) if h=='A' else (y,x)
                # Occupied arc: A before B forces AB red, since A
                # sees an earlier common c (it sees the S nine-clique),
                # and a,c,A,B,b,a would close. On the empty arc a
                # B before an A forces red by b,B,A,s,partner(s),b.
                r=((inside(A) and inside(B) and ar[A]<ar[B]) or
                   (not inside(A) and not inside(B) and br[B]<br[A]))
            red[x][y]=r
        # L,H store an extremal red path of the required length
        # starting at the low/high boundary. Reconstruct only on a hit.
        L=[[1]*n for _ in range(n)]; H=[[1]*n for _ in range(n)]
        for w in range(1,n):
            for x in range(n-w):
                y=x+w
                L[x][y]=max(L[x][y-1],1+H[x+1][y] if red[x][y] else 1)
                H[x][y]=max(H[x+1][y],1+L[x][y-1] if red[x][y] else 1)
                if max(L[x][y],H[x][y])<10: continue
                lo=L[x][y]>=10; d=10; picked=[]
                while d>1:
                    if lo:
                        while not (red[x][y] and H[x+1][y]>=d-1): y-=1
                        picked.append(x); x+=1
                    else:
                        while not (red[x][y] and L[x][y-1]>=d-1): x+=1
                        picked.append(y); y-=1
                    lo=not lo; d-=1
                picked.append(x if lo else y)
                assert len(set(picked))==10
                assert all(red[min(i,j)][max(i,j)] for i,j in zip(picked,picked[1:]))
                cut=tuple(sorted(origin[i] for i in picked if origin[i] is not None))
                assert cut, "base alone should have passed the red test"
                self.memo[q]=cut
                return cut
        self.memo[q]=()
        return ()

    def query(self,cap,stop):
        ass=[-rhs[k] for rhs,k in zip(self.rhs,cap) if k<len(rhs)]
        for _ in range(240):
            if monotonic()>stop: return None
            self.s.conf_budget(1800)
            z=self.s.solve_limited(assumptions=ass)
            if z is not True: return z
            m=set(self.s.get_model())
            gs={typ:[] for typ in 'AB'}
            for (g,typ),xs in self.lits.items():
                gs[typ].extend([(g,typ)]*sum(x in m for x in xs))
            assert all(len(q)==6 for q in gs.values())
            # The first two projections are EXACT marginals. For the
            # mixed red tests delete one type in any ambiguous gap:
            # no learned cut depends on an unexamined interleaving.
            proposals=[gs['A'],gs['B']]
            for h,k in (('A','B'),('B','A')):
                used={g for g,_ in gs[h]}
                proposals.append(gs[h]+[v for v in gs[k] if v[0] not in used])
            cut=False
            for q in proposals:
                sub=self.bad(tuple(sorted(q)))
                if not sub: continue
                self.s.add_clause([-self.lits[key][k-1] for key,k in Counter(sub).items()])
                self.stat['red-path multiset cuts']+=1
                cut=True
                break
            if not cut: return True
        return None

positions=set()
for u,v in combinations(range(40),2):
    if u+v>39: continue
    for inner,sz in ((True,v-u-1),(False,39-v+u)):
        if sz>=18: positions.add((u,v,inner))

def holes(k):
    u,v,inner=k
    return (v-u-1 if inner else 39-v+u)-18
def caps(t,u,v):
    a,b=sorted((t.index('a'),t.index('b')))
    return (u-a,v-u-b+a,39-v-(19-b))

compatible=set(); pending=set(); total=Counter()
# Prioritize the cases with many holes that deletion had not reached.
for k in [-1,9,8,10,7,11,6,12,5,13,4,14,3,15,2,16,1,17,0,18]:
    ids=good(max(0,k))
    sample=baseword(words[ids[0]],k)
    fit={uv for uv in positions if uv[2]==(k<0) and min(caps(sample,*uv[:2]))>=0}
    skipped=False
    for tix in ids:
        rel=fit-compatible
        if not rel: break
        if monotonic()>deadline-2:
            pending.update(rel); skipped=True; break
        t=baseword(words[tix],k)
        obj=Screen(t)
        for u,v,inn in sorted(rel,key=lambda uv:-holes(uv)):
            z=obj.query(caps(t,u,v),min(deadline,monotonic()+.22))
            total[str(z)]+=1
            if z is True: compatible.add((u,v,inn))
            if z is None: pending.add((u,v,inn))
        total.update(obj.stat); obj.s.delete()
    print("base cut",k,"eligible words",len(ids),"fitting positions",len(fit),
          "still without a compatible projection",len(fit-compatible),
          "stopped early",skipped,"elapsed",round(monotonic()-start,1),flush=True)

ruled=positions-compatible-pending
old=set()
for k in positions:
    u,v,inn=k; h=holes(k)
    if (h==0 or h==1 and (not inn or u<=7) or
        h==2 and (inn and u<=5 or not inn and u>=6) or
        h==3 and (inn and 1<=u<=3 or not inn and u>=7)): old.add(k)
print("c=18 one-arc inventory by holes",sorted(Counter(map(holes,positions)).items()),
      "marginal/mixed exclusions",len(ruled),"compatible relaxation",len(compatible),
      "undecided only",len(pending-compatible),"new beyond deletion",len(ruled-old),
      "cumulative one-arc c=18 exclusions",len(old|ruled),"of",len(positions),
      "queries",dict(total),flush=True)
print("new exact exclusions (u,v,inside,outside)",
      sorted((u,v,18 if inn else 0,0 if inn else 18) for u,v,inn in ruled-old),
      flush=True)
```
