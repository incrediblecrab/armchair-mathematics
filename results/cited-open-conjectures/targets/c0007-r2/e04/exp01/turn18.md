```python
from itertools import combinations as C, combinations_with_replacement as CW, permutations, product
from collections import Counter, defaultdict
from functools import cache
from time import monotonic
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

# At 211 red edges, test opposite 11-sides of the same regular K4.
# Keep the three residual vertices distinct. A root has zero blue cross
# degree. If an edge of X is red to z at both ends, its cross-blue rows
# must cover the red edges in Y-N_B(z), without using either root of Y.
start=monotonic()
ts={i:tuple(int(c,16) for c in s) for i,s in {
3:"111122223444458888acf",4:"111122223444458888ade",7:"111122223444458889ace",
8:"11112222344445888aacd",9:"111122223444478889acc",11:"11112222344445889aacc",
14:"11112222344455888aacc",15:"111122223444568889acc",17:"111122224445568889aac"
}.items()}
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b

# Independent short exclusion when there is only one irregular vertex z.
# Every 11-side must contain an irregular vertex (turn 16, all-regular
# column empty). In B(z), a red pair can therefore share no blue vertex
# besides z. Hence B(z) is a union of cliques of sizes <=4. An external
# vertex can hit only one clique, and hits either one vertex or all of it:
# two hits and a miss would give two common blues with the missed vertex.
# For s>=3, full external vertices form a blue clique (regular red pairs
# have <=2 common blues), so there are at most 5-s of them.
for deficit in (1,3,5):
    lb=[]
    for p in range(1,5):
        for ss in CW(range(1,5),p):
            if sum(ss)!=7+deficit: continue
            def needed(s):
                demand=s*(7-s)
                return min(k for k in range(26) if
                           k+(s-1)*(min(k,5-s) if s>=3 else k)>=demand)
            lb.append((sum(map(needed,ss)),ss))
    print("sole irregular deficit",deficit,"minimum distinct external vertices needed",
          min(lb),"available",17-deficit,flush=True)
    assert min(lb)[0]>17-deficit

def hosts():
    gs=[nx.empty_graph(1)]
    for k in range(1,11):
        buckets=defaultdict(list)
        for g in gs:
            N=[sum(1<<j for j in g[i]) for i in range(k)]
            aut=list(GraphMatcher(g,g).isomorphisms_iter()); seen=set()
            for s in range(1,1<<k):
                if s in seen: continue
                q=list(bits(s))
                seen.update(sum(1<<p[i] for i in q) for p in aut)
                if any(not (a&s) for i,a in enumerate(N) if not s>>i&1): continue
                B=[(a&~s)|(1<<k) if s>>i&1 else a for i,a in enumerate(N)]+[s]
                if max(a.bit_count() for a in B)>5: continue
                if any(not (B[i]>>j&1 or B[i]&B[j]) for i,j in C(range(k+1),2)):continue
                if any(all(not (B[i]>>j&1) for i,j in C(T,2)) for T in C(range(k+1),6)):continue
                h=nx.empty_graph(k+1)
                h.add_edges_from((i,j) for i,j in C(range(k+1),2) if B[i]>>j&1)
                key=tuple(sorted(a.bit_count() for a in B))
                if not any(nx.is_isomorphic(h,v) for v in buckets[key]): buckets[key].append(h)
        gs=[h for bucket in buckets.values() for h in bucket]
    return gs

V=range(11); full=2047
def orderable(N,g):
    aut=[tuple(p[i] for i in V) for p in GraphMatcher(g,g).isomorphisms_iter()]
    order=[]; before=[0]*11; outer=[0]*11
    def dfs(S,later,union,forbid,stab):
        if S==full: return True
        cand=full&~(S|forbid)
        while cand:
            b=cand&-cand; v=b.bit_length()-1
            if len(stab)>1:
                cand &= ~sum(1<<w for w in {p[v] for p in stab})
                sub=[p for p in stab if p[v]==v]
            else: cand-=b; sub=stab
            m=later&N[v]; ban=forbid
            if m:
                c=next(w for w in reversed(order) if m>>w&1)
                for u in bits(before[c]&N[v]): ban|=outer[u]
            before[v]=S; outer[v]=union&N[v]; order.append(v)
            if dfs(S|b,later|(S&N[v]),union|N[v],ban,sub): return True
            order.pop()
        return False
    return dfs(0,0,0,0,aut)

def marked():
    pending=hosts(); seen=defaultdict(list); out=[]
    while pending:
        g=pending.pop()
        d=tuple(g.degree(i) for i in V)
        key=tuple(sorted((d[i],tuple(sorted(d[j] for j in g[i]))) for i in V))
        if any(nx.is_isomorphic(g,h) for h in seen[key]): continue
        seen[key].append(g)
        E=list(g.edges)
        if len(E)>21:
            for i,j in E:
                if sum(max(0,3-d[v]+int(v in (i,j))) for v in V)>2:continue
                h=g.copy(); h.remove_edge(i,j); pending.append(h)
        if len(E)>26: continue
        N=tuple(sum(1<<j for j in g[i]) for i in V)
        ok=None; aut=None; visited=set()
        for D in (1,2):
            for Q in CW(V,D):
                if Q in visited: continue
                ds=tuple(Q.count(i) for i in V)
                w=tuple(d[i]-3+ds[i] for i in V)
                if min(w)<0 or any(w[i]+w[j]<(2 if ds[i] or ds[j] else 3) for i,j in E):continue
                if ok is None: ok=orderable(tuple(full^(1<<i)^N[i] for i in V),g)
                if not ok: break
                if aut is None: aut=list(GraphMatcher(g,g).isomorphisms_iter())
                visited.update(tuple(sorted(p[v] for v in Q)) for p in aut)
                stab=[p for p in aut if tuple(sorted(p[v] for v in Q))==Q]
                done=set()
                for u,v in permutations(V,2):
                    if v not in g[u] or ds[u] or ds[v] or (u,v) in done: continue
                    done.update((p[u],p[v]) for p in stab)
                    out.append((N,ds,w,u,v))
    return out
S=marked()
print("rooted, deficit-marked 11-side orbits",dict(Counter(sum(x[1]) for x in S)),
      "sec",round(monotonic()-start,1),flush=True)

# For each leftover vertex enumerate its attachment to a side. Ignore the
# other two vertices initially. sig=(arm count, restricted cover number,
# upper bound on opposite cover number, matching lower bound).
@cache
def column(i,f):
    N,ds,w,u,v=S[i]; roots=(1<<u)|(1<<v)
    fixed=((f&1)<<u)|((f>>1)<<v)
    cap=tuple(0 if q in (u,v) else w[q] for q in V)
    @cache
    def alpha(T):
        if not T:return 0
        b=T&-T
        return max(alpha(T-b),1+alpha((T-b)&~N[b.bit_length()-1]))
    @cache
    def matching(T):
        if not T:return 0
        b=T&-T; U=T-b
        return max([matching(U)]+[1+matching(U^(1<<j)) for j in bits(N[b.bit_length()-1]&U)])
    out=defaultdict(list)
    for m in range(2048):
        if m&roots!=fixed or any(w[x]==0 for x in bits(m)):continue
        if alpha(m)>=5:continue
        R=full^m
        # A cover excluding the two roots contains their entire induced
        # neighbourhood. The rest is an ordinary minimum vertex cover.
        forced=0
        for a in bits(R&roots): forced|=N[a]&R
        if forced&roots:continue
        free=R&~(forced|roots)
        tau=forced.bit_count()+free.bit_count()-alpha(free)
        limit=min((cap[a]+cap[b] for a,b in C(tuple(bits(R)),2) if N[a]>>b&1),default=100)
        pack=max(matching(R),forced.bit_count())
        out[m.bit_count(),tau,limit,pack].append(m)
    return dict(out)

def spec(t,I,Z):
    a,b=I
    flags=tuple(((z>>a)&1)+2*((z>>b)&1) for z in Z)
    du=1+t.count(1<<b); dv=1+t.count(1<<a)
    return du,dv,flags
@cache
def sidecases(sp):
    a,b,flags=sp
    return tuple(i for i,(N,ds,w,u,v) in enumerate(S)
                 if N[u].bit_count()==a and N[v].bit_count()==b
                 and sum(bool(f&1) for f in flags)==w[u] and sum(bool(f&2) for f in flags)==w[v])
@cache
def cols(i,fx,j,fy,d,c):
    out=[]
    for (a,tx,ux,px),ms in column(i,fx).items():
        for (b,ty,uy,py),ns in column(j,fy).items():
            if a+b==d and tx<=uy and ty<=ux and max(px*ty,py*tx)<=c:
                out.append((a,tuple(ms),tuple(ns)))
    return tuple(out)

@cache
def triple_ok(i,ms,ns,ps):
    w=S[i][2]
    unavailable=sum(1<<v for v in V if not w[v])
    one=sum(1<<v for v in V if w[v]==1)
    two=sum(1<<v for v in V if w[v]==2)
    for m in ms:
        for n in ns:
            if m&n&one:continue
            bad=unavailable|((m|n)&one)|(m&n&two)
            if any(not p&bad for p in ps):return True
    return False

def probe(ti,A,B,Z):
    sx,sy=spec(ts[ti],A,Z),spec(ts[ti],B,Z)
    X,Y=sidecases(sx),sidecases(sy)
    stats=Counter(); passed=[]; seen=set()
    for i,j in product(X,Y):
        wx,wy=S[i][2],S[j][2]
        dz=3-sum(S[i][1])-sum(S[j][1])
        if dz<0:continue
        for zz in CW(range(3),dz):
            for edges in range(8):
                inner=list(C(range(3),2))
                deg=tuple(7+zz.count(q)-sum(1 for k,p in enumerate(inner) if q in p and edges>>k&1)
                          for q in range(3))
                twice=sum(wx)+sum(wy)-sum(deg)
                if twice<0 or twice%2:continue
                c=twice//2
                stats['budget']+=1
                L=[cols(i,sx[2][q],j,sy[2][q],deg[q],c) for q in range(3)]
                if not all(L):continue
                stats['per-column']+=1
                target=sum(wx)-c
                ok=False
                for l in product(*L):
                    if sum(r[0] for r in l)!=target:continue
                    if triple_ok(i,*(r[1] for r in l)) and triple_ok(j,*(r[2] for r in l)):
                        ok=True; break
                if ok:
                    stats['joint budget']+=1; seen.add((i,j))
                    if not passed:passed.append((i,j,zz,edges,c))
    print("template",ti,"inner roots",A,B,"z masks",Z,"rooted side counts",(len(X),len(Y)),
          "tests",dict(stats),"surviving side pairs",len(seen),"first",passed[:1],flush=True)

for ti,t in ts.items():
    for A in [(0,1),(0,2),(0,3)]:
        B=tuple(sorted(set(range(4))-set(A))); k=sum(1<<a for a in A)
        if sum(not (m&~k) for m in t)!=9 or sum(not (m&k) for m in t)!=9:continue
        Z=tuple(m for m in t if m&k and m&~k)
        assert len(Z)==3
        if monotonic()-start>245:
            print("remaining splits untested",flush=True);raise SystemExit
        probe(ti,A,B,Z)
print("seconds",round(monotonic()-start,2))
```
