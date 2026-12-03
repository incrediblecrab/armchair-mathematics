```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement, permutations
from operator import or_
from time import monotonic
import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Remaining one-high/high-diagonal profiles. Do not prescribe which high
# vertices absorb the degree surplus: impose lower bounds on those margins.
start = monotonic()
ALL = 32767
pc = np.array([i.bit_count() for i in range(32768)], dtype=np.int16)
def bits(m):
    m = int(m)
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def canon(g, color, marks):
    def rec(i, parent):
        return str(color[i])+('z' if i in marks else 'a')+'('+''.join(
            sorted(rec(j,i) for j in g[i] if j!=parent))+')'
    return min(rec(i,None) for i in g)

trees = []
for m in (7,8,9):
    for g in nx.nonisomorphic_trees(m):
        deg = dict(g.degree())
        if m+sum(d==1 for d in deg.values())>11: continue
        old = nx.bipartite.color(g)
        seen = set()
        for flip in range(2):
            c = {i:x^flip for i,x in old.items()}
            key = canon(g,c,())
            if key in seen: continue
            seen.add(key)
            R = sorted(i for i in g if not c[i])
            C = sorted(i for i in g if c[i])
            if max(len(R),len(C))>5: continue
            es = tuple((a,b) for a,i in enumerate(R) for b,j in enumerate(C) if g.has_edge(i,j))
            sig = {(a,b):canon(g,c,{R[a] if a>=0 else None,C[b] if b>=0 else None})
                   for a in range(-1,len(R)) for b in range(-1,len(C))}
            trees.append((len(R),len(C),es,sig))

def groups(E,q,p):
    return [(k,v,[e for e,ij in enumerate(E) if ij[k]==v])
            for k,n in ((0,q),(1,p)) for v in range(n+1)]

def pack(G,lo,hi):
    while all(l<=h for l,h in zip(lo,hi)):
        moved = False
        for k,v,g in G:
            if len(g)<2: continue
            mn = [lo[e] if k else 13-hi[e] for e in g]
            room = 10+len(g)-sum(mn)
            if room<0: return False
            for e,m in zip(g,mn):
                if k and m+room<hi[e]: hi[e]=m+room; moved=True
                if not k and 13-m-room>lo[e]: lo[e]=13-m-room; moved=True
        if not moved: return True
    return False

def forests(q,p):
    for t,u in combinations_with_replacement(range(len(trees)),2):
        pieces = [trees[t],trees[u]]
        if sum(z[0] for z in pieces)!=q+1 or sum(z[1] for z in pieces)!=p+1: continue
        E=[]; R=[]; C=[]
        for k,(nr,nc,es,_) in enumerate(pieces):
            E.extend((i+len(R),j+len(C)) for i,j in es)
            R.extend((k,i) for i in range(nr)); C.extend((k,j) for j in range(nc))
        dr=Counter(i for i,j in E); dc=Counter(j for i,j in E)
        G=groups(E,q,p)
        if not pack(G,[2+(dr[i]==1) for i,j in E],[11-(dc[j]==1) for i,j in E]): continue
        seen=set()
        for i,(r,ri) in enumerate(R):
            for j,(c,cj) in enumerate(C):
                if (i,j) in E: continue
                sig=tuple(sorted(z[3][ri if k==r else -1,cj if k==c else -1]
                                 for k,z in enumerate(pieces)))
                if sig in seen: continue
                seen.add(sig)
                rs=sorted(set(range(q+1))-{i},key=lambda v:(dr[v],v))+[i]
                cs=sorted(set(range(p+1))-{j},key=lambda v:(dc[v],v))+[j]
                yield tuple(sorted((rs.index(a),cs.index(b)) for a,b in E))

class Side:
    def __init__(self,n):
        self.n=n; mask=(1<<n)-1
        self.pairs=list(combinations(range(n),2))
        a=np.arange(1<<(n+1))
        self.sub=(a[:,None]>>np.arange(n+1))&1
        states=[(u,b) for u in a.tolist() for b in range(mask+1)
                if not u&b and (mask&~(u|b)).bit_count()<=2]
        self.u,self.b=np.array(states).T
        self.o=pc[mask&~(self.u|self.b)]
        self.sid=np.full((len(a),mask+1),-1,dtype=np.int16)
        self.sid[self.u,self.b]=np.arange(len(states))
        self.base=np.empty((len(states),len(a)),dtype=np.int16)
        self.flags=np.empty_like(self.base)
        self.must=np.empty(len(states),dtype=np.int16)
        self.bad=np.empty(len(states),dtype=bool)
        w=1<<np.arange(n)
        for s,(u,b) in enumerate(states):
            cnt=np.where((b>>np.arange(n))&1,pc[a&~u,None],pc[a,None])-self.sub[:,:n]
            self.base[s]=np.minimum(cnt,3).sum(1)
            self.flags[s]=(cnt>=3)@w
            self.must[s]=int((cnt[-1]==2)@w)
            self.bad[s]=cnt[-1].min()<2

    @lru_cache(None)
    def table(self,t):
        # Cover the high-row lower bounds by flow into low-column capacities.
        # Then fill each column independently to its required degree 2 or 3.
        # The latter step requires enough allowed cells in the full row set.
        assert min(t)>=0 and sum(t)<=3*self.n-2
        sl=self.base-(self.sub@np.array(t,dtype=np.int16))
        ok0=np.flatnonzero((sl.min(1)>=0)&~self.bad)
        fl=self.flags[ok0]; sl=sl[ok0]
        hits=np.full((1<<(self.n+1),3),3,dtype=np.int8)
        poss=np.zeros(len(self.u),dtype=np.uint32)
        for h,(i,j) in enumerate(self.pairs):
            m=(1<<i)|(1<<j)
            ok=ok0[((self.must[ok0]&~m)==0)&np.all(pc[fl&m]<=sl,axis=1)]
            poss[ok]|=np.uint32(1<<h)
            np.minimum.at(hits,(self.u[ok],self.o[ok]),pc[self.b[ok]&m])
        return hits,poss

@lru_cache(None)
def side(n): return Side(n)

def local_sizes(E,q,p):
    Q,P=side(q),side(p)
    tq,tp=[tuple(4-sum(x[k]==v for x in E) for v in range(n+1)) for k,n in ((0,q),(1,p))]
    hq,aq=Q.table(tq); hp,ap=P.table(tp)
    row=np.zeros((q+1,1<<(p+1)),dtype=np.int16)
    for e,(i,j) in enumerate(E): row[i]+=(32+e)*P.sub[:,j]
    cross=np.zeros((1<<(q+1),1<<(p+1)),dtype=np.int16)
    for i in range(q+1):
        b=1<<i; cross[b:2*b]=cross[:b]+row[i]
    u,v=np.nonzero((cross>=32)&(cross<32+len(E)))
    uz=u>>q; vz=v>>p
    both=(uz&vz)!=0
    zsep=1-(uz|vz)
    eid=cross[u,v]-32
    lo=np.full(len(E),13); hi=np.zeros(len(E),dtype=int)
    for oq in range(3):
        for op in range(3-oq):
            x=pc[u]+p-pc[v&((1<<p)-1)]-op
            ok=~both&(oq+op+zsep==2)&(x>=2)&(x<=11)&(hq[u,oq]+hp[v,op]<=2)
            np.minimum.at(lo,eid[ok],x[ok]); np.maximum.at(hi,eid[ok],x[ok])
    return lo.tolist(),hi.tolist(),cross,aq,ap

dels=[sum(1<<v for v in s) for n in range(3) for s in combinations(range(15),n)]
assert len(dels)==121

class PlacementTest:
    def __init__(self,q,p):
        self.q,self.p=q,p
        Q,P=side(q),side(p)
        self.L=[tuple(zip(a,b)) for a in P.pairs for bb in Q.pairs for b in permutations(bb)]
        arr=np.array(self.L)
        self.endpoint=[]
        for k,B in ((0,P),(1,Q)):
            self.endpoint.append([sum(1<<l for l,L in enumerate(self.L)
                                      if tuple(sorted(e[k] for e in L))==t) for t in B.pairs])
        self.full=(1<<len(self.L))-1
        self.clean=[]
        for i in range(1<<p):
            j=np.arange(1<<q)[:,None,None]
            ok=~((((i>>arr[None,:,:,0])&1)&((j>>arr[None,:,:,1])&1)).any(2))
            self.clean.append([int.from_bytes(b,'little') for b in np.packbits(ok,axis=1,bitorder='little')])
        parts=[]; v=np.arange(32768,dtype=np.int32)
        for S in dels[16:]:
            x=v[((v&S)==0)&(pc[v]>=2)&(pc[v]<=11)]
            parts.append(np.stack([x,ALL^(x|S)]))
        X,Y=np.concatenate(parts,axis=1)
        u=X&((1<<(q+1))-1); v=(Y>>(q+1))|(((Y>>q)&1)<<p)
        self.xp=X>>(q+1); self.yq=Y&((1<<q)-1)
        key=(u<<(p+1))|v; idx=np.argsort(key,kind='stable')
        self.ptr=np.searchsorted(key[idx],np.arange(65537))
        self.qs=Q.sid[u,self.yq][idx]; self.ps=P.sid[v,self.xp][idx]
        self.X,self.Y,self.xp,self.yq=X[idx],Y[idx],self.xp[idx],self.yq[idx]
        assert min(self.qs.min(),self.ps.min())>=0

    @lru_cache(None)
    def expand(self,m,k):
        return reduce(or_,(self.endpoint[k][i] for i in bits(m)),0)

    def filter(self,E,lo,hi,cross,aq,ap):
        ds=[]; ms=[]
        X,Y=self.X,self.Y
        for e in range(len(E)):
            bins=np.flatnonzero(cross.ravel()==32+e)
            ix=np.concatenate([np.arange(self.ptr[i],self.ptr[i+1]) for i in bins])
            ix=ix[(pc[X[ix]]>=lo[e])&(pc[X[ix]]<=hi[e])]
            m=[self.expand(int(a),1)&self.expand(int(b),0)&self.clean[c][d]
               for a,b,c,d in zip(aq[self.qs[ix]],ap[self.ps[ix]],self.xp[ix],self.yq[ix])]
            ds.append(ix[np.fromiter(map(bool,m),bool,count=len(m))])
            ms.append([x for x in m if x])
        common=reduce(lambda a,b:a&b,(reduce(or_,m,0) for m in ms),self.full)
        if not common: return 0,None,None
        links=[]
        for k,v,g in groups(E,self.q,self.p):
            if len(g)<2: continue
            S=X if k else Y
            n=self.p if k else self.q
            for e,f in combinations(g,2):
                a,ii=np.unique(S[ds[e]],return_inverse=True)
                b,jj=np.unique(S[ds[f]],return_inverse=True)
                union=a[:,None]|b
                low=union>>(self.q+1) if k else union&((1<<self.q)-1)
                u,w=np.nonzero(((a[:,None]&b)==0)&(pc[low]<=n-(v<n)-(4-len(g))))
                links.append((e,f,ii.tolist(),jj.tolist(),len(a),len(b),u.tolist(),w.tolist()))
        while common:
            moved=False
            for e,f,ii,jj,na,nb,u,w in links:
                A=[0]*na; B=[0]*nb
                for i,m in zip(ii,ms[e]): A[i]|=m&common
                for j,m in zip(jj,ms[f]): B[j]|=m&common
                sa=[0]*na; sb=[0]*nb
                for i,j in zip(u,w): sa[i]|=B[j]; sb[j]|=A[i]
                for h,idx,sup in ((e,ii,sa),(f,jj,sb)):
                    prev=ms[h]; nxt=[m&sup[i] for m,i in zip(prev,idx)]
                    if nxt!=prev:
                        ms[h]=nxt; moved=True
                        common&=reduce(or_,nxt,0)
                        if not common: return 0,None,None
            if not moved: break
        return common,ds,ms

def reach(D,i,live):
    seen=fr=1<<i
    while fr:
        z=reduce(or_,(D[u] for u in bits(fr)),0)
        fr=z&live&~seen; seen|=fr
    return seen

def joint(E,T,li,ds,ms):
    q,p=T.q,T.p
    H=[(i,q if j==p else q+1+j) for i,j in E]
    F=set(H)|{(q+1+i,j) for i,j in T.L[li]}
    pool=IDPool(); cnf=[]
    A={(i,j):pool.id() for i in range(15) for j in range(15)
       if i!=j and ((i<=q and j<q) or (i>q and j>=q))}
    for k in (0,1):
        for v in range(15):
            high=(v<=q if k==0 else v>=q)
            d=(4 if high else 3)-sum(e[k]==v for e in F)
            lits=[z for e,z in A.items() if e[k]==v]
            enc=CardEnc.atleast if high else CardEnc.equals
            cnf.extend(enc(lits,d,vpool=pool,encoding=EncType.seqcounter).clauses)
    R=[[pool.id() for i in range(15)] for e in E]
    C=[[pool.id() for i in range(15)] for e in E]
    for k,v,g in groups(E,q,p):
        V=R if k else C
        for e,f in combinations(g,2):
            cnf.extend([[-V[e][i],-V[f][i]] for i in range(15)])
    for e in range(len(E)):
        sels=[]
        for d,m in zip(ds[e],ms[e]):
            if not (m>>li)&1: continue
            s=pool.id(); sels.append(s)
            cnf.extend([[-s,R[e][i]] for i in bits(T.X[d])])
            cnf.extend([[-s,C[e][i]] for i in bits(T.Y[d])])
        cnf.append(sels)
        cnf.extend([[-R[e][i],-C[e][j],-z] for (i,j),z in A.items()])
    with Solver(name='g4',bootstrap_with=cnf) as solver:
        while monotonic()-start<250:
            solver.conf_budget(3000)
            res=solver.solve_limited()
            if res is None: return 'budget'
            if not res: return 'UNSAT'
            model=set(solver.get_model())
            arcs=F|{ij for ij,z in A.items() if z in model}
            D=[sum(1<<j for i,j in arcs if i==v) for v in range(15)]
            added=0
            for S in dels:
                live=ALL^S
                for i in bits(live):
                    x=reach(D,i,live); y=live^x
                    if not y: continue
                    assert not any((x>>u)&(y>>v)&1 for u,v in F)
                    solver.add_clause([z for (u,v),z in A.items() if (x>>u)&(y>>v)&1])
                    added+=1; break
            if added: continue
            assert len(arcs)==54 and not any(D[i].bit_count()==sum(j==i for u,j in arcs)==3 for i in range(15))
            cert=[]
            for i,j in sorted(arcs):
                B=D[:]; B[i]^=1<<j
                for S in dels[16:]:
                    if S&((1<<i)|(1<<j)): continue
                    x=reach(B,i,ALL^S); y=ALL^(x|S)
                    if y>>j&1:
                        assert sum((D[u]&y).bit_count() for u in bits(x))==1
                        cert.append((i,j,S,x,y)); break
                else: raise AssertionError((i,j))
            print("COUNTEREXAMPLE row masks",D,"certificates i,j,S,X,Y",cert,flush=True)
            return 'certified'
        return 'budget'

pending=[]
for q,p in ((7,7),(8,6)):
    cases=list(forests(q,p))
    status=Counter(); placement_hist=Counter()
    T=None
    for E in cases:
        lo,hi,cross,aq,ap=local_sizes(E,q,p)
        if any(l>h for l,h in zip(lo,hi)): status['empty']+=1; continue
        if not pack(groups(E,q,p),lo,hi): status['size-fail']+=1; continue
        if T is None: T=PlacementTest(q,p)
        common,ds,ms=T.filter(E,lo,hi,cross,aq,ap)
        placement_hist[common.bit_count()]+=1
        if not common: status['placement/disjoint-fail']+=1; continue
        status['to-joint']+=1
        pending.append((E,T,common,ds,ms))
    print("profile",(p,q,2,14),"marked forests after component and basic packing bounds",len(cases),
          "outcomes",dict(status),"light-placement survival histogram",dict(placement_hist),
          "seconds",round(monotonic()-start,1),flush=True)

total=sum(common.bit_count() for E,T,common,ds,ms in pending)
out=Counter()
for E,T,common,ds,ms in sorted(pending,key=lambda s:s[2].bit_count()):
    for li in bits(common):
        if monotonic()-start>=250: break
        r=joint(E,T,li,ds,ms); out[r]+=1
        if r=='certified': raise SystemExit
print("joint placement outcomes",dict(out),"not started",total-sum(out.values()),
      "seconds",round(monotonic()-start,1))
```
