```python
from pathlib import Path
src = r'''
from itertools import combinations
from time import monotonic
from collections import Counter
import json
from pysat.solvers import Solver
from mc5ap7_anchor_sat_v1 import Formula

# At q=12 every vertex is saturated, so physical vertex 0 can be the
# anchor. Name its 18 red neighbours 1..18 and its eight blue neighbours
# 19..26, each in physical order. Do not prescribe their interleaving.
class Regular(Formula):
    def __init__(self):
        super().__init__()
        V = range(27)
        self.ij = list(combinations(V,2))
        self.E = E = {p:self.var() for p in self.ij}
        self.merge = G = {(i,j):self.var() for i in range(19) for j in range(19,27)}
        self.ap_gate = self.var()
        def neg(x):
            return not x if type(x) is bool else -x
        def add(*xs):
            if any(x is True for x in xs): return
            self.cnf.append([x for x in xs if x is not False])
        def lt(i,j):
            if i==j: return False
            if i>j: return neg(lt(j,i))
            return G.get((i,j),True)
        def edge(i,j):
            return E[min(i,j),max(i,j)]
        for (i,j),x in G.items():
            if i==0: add(x)
            if i: add(-x,G[i-1,j])
            if j<26: add(-x,G[i,j+1])
        for j in range(1,27):
            add(E[0,j] if j<=18 else -E[0,j])
        for i in V:
            d=self.unary([-edge(i,j) for j in V if j!=i],9)
            add(d[7]); add(-d[8])

        # Red two-step reachability, followed by two such paths and a chord.
        dirs=[(i,j) for i in V for j in V if lt(i,j) is not False]
        two={p:self.var() for p in dirs}
        for i,j in dirs:
            for h in V:
                if (i,h) not in two or (h,j) not in two: continue
                add(neg(lt(i,h)),neg(lt(h,j)),-edge(i,h),-edge(h,j),two[i,j])
                add(-two[i,h],-two[h,j],-edge(i,j))

        # Inward blue path; prev[i,j] is oriented low to high even when
        # the last traversal step was from high to low.
        prev={}
        for i,j in dirs:
            x=self.var()
            add(neg(lt(i,j)),edge(i,j),x)
            prev[i,j]=x
        for t in range(2,7):
            cur={}
            for i,j in dirs:
                end=self.var() if t<6 else -self.ap_gate
                used=False
                for h in V:
                    p=(h,j) if t%2==0 else (i,h)
                    order=lt(h,i) if t%2==0 else lt(j,h)
                    if p in prev and order is not False:
                        add(-prev[p],neg(order),neg(lt(i,j)),edge(i,j),end)
                        used=True
                if used and t<6: cur[i,j]=end
            prev=cur

        # Cyclic orientation of a triple in the merge of the two chains.
        cyc={}
        for i,j,k in combinations(V,3):
            if k<19 or i>=19:
                cyc[i,j,k]=True
            else:
                a,b,z=(i,j,k) if j<19 else (j,k,i)
                left,right=lt(z,a),lt(b,z)
                x=self.var()
                add(-x,left,right);add(x,neg(left));add(x,neg(right))
                cyc[i,j,k]=x
        def orient(v,i,j):
            x=cyc[tuple(sorted((v,i,j)))]
            return neg(x) if ((v>i)+(v>j)+(i>j))%2 else x

        # In each of the 27 saturated neighbourhoods use three six-cliques.
        # This is implied by avoidance, but propagates before a whole MC5
        # or AP7 has been assigned.
        self.rank=rank={}
        for v in V:
            N=[i for i in V if i!=v]
            for i in N:
                r=rank[v,i]=[self.var() for _ in range(3)]
                add(-edge(v,i),*r)
                for x in r: add(-x,edge(v,i))
                for x,y in combinations(r,2): add(-x,-y)
            for a in range(3):
                d=self.unary([rank[v,i][a] for i in N],7)
                add(d[5]);add(-d[6])
            for i,j in combinations(N,2):
                o=orient(v,i,j)
                for a in range(3):
                    for b in range(3):
                        add(-edge(i,j),-rank[v,i][a],-rank[v,j][b],
                            False if a==b else o if a<b else neg(o))

    def core(self,word,rm,bm):
        assert word[0]=="3"
        A=[self.rank[0,i][int(word[i])] for i in range(1,19)]
        for h,p in enumerate(combinations(range(19),2)):
            if (rm>>h)&1: A.append(self.E[p])
            if (bm>>h)&1: A.append(-self.E[p])
        return A

    def seed(self):
        w=list(map(int,"576766788800011122233344545"))
        def red(i,j): return (w[i]-w[j])%9 not in (0,1,8)
        f=[0]+[j for j in range(1,27) if red(0,j)]+[j for j in range(1,27) if not red(0,j)]
        assert len(f)==27 and sum(red(0,j) for j in range(1,27))==18
        return ([e if red(f[i],f[j]) else -e for (i,j),e in self.E.items()]
                +[x if f[i]<f[j] else -x for (i,j),x in self.merge.items()])

    def certificate(self,model):
        pos={x for x in model if x>0}
        seq=sorted(range(27),key=lambda j: (
            j+sum(self.merge[j,x] not in pos for x in range(19,27)) if j<19
            else j-19+sum(self.merge[x,j] in pos for x in range(19))))
        def red(i,j):
            a,b=sorted((seq[i],seq[j]))
            return self.E[a,b] in pos
        mask=sum(1<<h for h,(i,j) in enumerate(self.ij) if red(i,j))
        m=sum(red(a,b) and red(b,c) and red(c,d) and red(d,e) and red(a,e)
              for a,b,c,d,e in combinations(range(27),5))
        n=sum(not any((red(a,g),red(b,g),red(b,f),red(c,f),red(c,e),red(d,e)))
              for a,b,c,d,e,f,g in combinations(range(27),7))
        print("physical red mask",hex(mask),"red edges",mask.bit_count(),
              "MC5",m,"/80730 AP7",n,"/888030",flush=True)
        return m,n

if __name__=="__main__":
    start=monotonic()
    cores=[(w,int(r,16),int(b,16)) for w,r,b in json.load(open("mc5ap7_anchorcores_v1.json"))
           if w.startswith("3")]
    assert len(cores)==81
    pairs=list(combinations(range(19),2))
    inc=[sum(1<<h for h,p in enumerate(pairs) if i in p) for i in range(19)]
    excluded={w:"core blue degree >8" for w,r,b in cores
              if any((b&z).bit_count()>8 for z in inc)}
    work=[c for c in cores if c[0] not in excluded]
    work.sort(key=lambda c:(-(c[1]|c[2]).bit_count(),c[0]))
    F=Regular()
    print("q=12 first-anchor profiles",len(cores),"degree-pruned",len(excluded),
          "SAT size",F.nv,len(F.cnf),flush=True)
    with Solver(name="g4",bootstrap_with=F.cnf) as s:
        seed=F.seed()
        assert s.solve(assumptions=seed+[-F.ap_gate])
        assert F.certificate(s.get_model())==(0,4)
        assert not s.solve(assumptions=seed+[F.ap_gate])
        s.add_clause([F.ap_gate])
        for budget in (1200,6500,25000,85000):
            tested=0
            for w,r,b in work:
                if w in excluded: continue
                if monotonic()-start>235: break
                s.set_phases(seed)
                s.conf_budget(budget)
                ans=s.solve_limited(assumptions=F.core(w,r,b))
                tested+=1
                if ans is True:
                    assert F.certificate(s.get_model())==(0,0)
                    raise SystemExit
                if ans is False: excluded[w]="SAT-refuted"
            print("budget",budget,"tested",tested,"excluded",dict(Counter(excluded.values())),
                  "unresolved",81-len(excluded),"cumulative conflicts",s.accum_stats()["conflicts"],
                  "seconds",round(monotonic()-start,1),flush=True)
            if len(excluded)==81 or monotonic()-start>235: break
    with open("mc5ap7_regular_refuted_v1.json","w") as f: json.dump(excluded,f)
    print("unresolved physical core words:",[w for w,_,_ in work if w not in excluded],flush=True)
'''
Path("mc5ap7_regular_merge_v1.py").write_text(src)
exec(compile(src,"mc5ap7_regular_merge_v1.py","exec"))
```
