```python
import base64, hashlib, time, zlib
from collections import Counter, defaultdict
from itertools import combinations, product
import networkx as nx
from pysat.solvers import Minisat22

packed = r"""c-n=RZFAZ<6otR@r;hw0L~1}#w^fL{l~bB%cG?+3oYb9VXMg)%3BLfglrNcy&m&#kqbuo>{rmhO%8p#@^tai{{*$JeuF4;H!-Jl!`!7)(-{BR@W+vS?wpr|B7N>YYX4tRxYnrj-dlWBlM5gdx|Fs`aU%$;Z!wg7bn&V#5pJm+&?Ia>%`X2Ed^I}2}R#4Z13oF<!@M5+-$B=j8NpcoPT2&My+v7oW+Ge4X4UghPD;+arIo6F&tFiKFs~XvbW^-amR6c6Hg{tvpuC+E_7jNE;a|s|xDFsTIVNqi@t;OKRH!gMKs!44H`4c;Hsr448<Rs$eT3evPM#LO*VdH(g^pi3yOUdt`avTJH3%~p#@H&#SM;JGhl?HFRlh4M&nkTt{O7LQ=4<0#pa^;h29H->FVYD8}w5bg09Q$DKweiWBlcz^7I$4k8wwe;ELfkh#IY(CEb4YIRS^4Ev1%5I5x*`**$dMe|l^dS7c`v=POKjQY-Io}{UT|sUox)n(%H#-=4ek|oa+rKn^f`7qAlFt-r{xHeVjFu(KTe+-4bfOR?@AG-%rr--4d-nk9|azgfe=p+B}c@K+M?1-8(T9=bxSZ-3Z7W+Dq*KtpMnG(iB*{RM<5Fj^_gfc345&2A1iIxcY(LPpC}D`oFeGtLZ&!Knt<&M4pW3X+g-NvQ;>KS;5}h$l~FDc1)t7#f-rahmhTYn&!OlR_Y=3Cj){}oxocwMJY_=dae(#o$xxNw62pB)****GP65K$DxbeYRQ6E}5)I~=pE#V?(fEm@W}J>|9U$CF`6*0P_A&MnFPcT+C`4=(UFHG8KvmclL4sBq1y=gU`JudiNX8U<mi7V7eUDMQFUn7}u2()nvskeop(vGI#{?0@&{U`0?vo#1iZIdOOBN)GaTVSY<0^D7ps@D`m~QMHR5TNW>Z|apMtlkr72+a5XqGAzb&&WpuArNjo*esB1PSsZJ%x!1sdtX7i;|BBO^+kJknS>_bp49>YtpeR!hlT?LvJCef5?MGPCdefW4A2??f&xmUcYD)Wa~#>VcGdH>J;eOG^iV_g^v*SYN(BECvtDMA#E@8ArBI33_Ir`#Ne2xr@^qdw{4Ab$GX-NQ98mkJ}Wg5rE85OqrTqG@pDYL_D8txXeB43^!*dCX^<5GLfhY9*Xua{5IC=t+E!poKQZbtab8DF7Zv^%Llt@m8|8oDWln("""
payload = zlib.decompress(base64.b85decode(packed))
assert hashlib.sha256(payload).hexdigest() == '942dc34fc063542189c883726402447afd78e3d69deba207623538b49a3b7e9f'
codes = payload.splitlines()
pairs = tuple(combinations(range(4),2))
def norm(t):
    d = {}
    return tuple(d.setdefault(c,len(d)) for c in t)
def turns(t):
    return [tuple(t[(j+s*i)%5] for i in range(5)) for j in range(5) for s in (-1,1)]
def proper(t):
    return all(t[i]!=t[i-1] for i in range(5))
def cap(t):
    return len(set(t[:3]))==len(set(t[2:]))==3
T = sorted({norm(t) for t in product(range(4),repeat=5)
            if proper(t) or any(map(cap,turns(t)))})
three = [t for t in T if proper(t) and len(set(t))==3]
assert len(T)==20 and len(three)==5

def autos(G,R):
    r = next(v for v in G if len(R[v])==5)
    a = R[r][0]
    D = {v:{w:j for j,w in enumerate(R[v])} for v in G}
    result = []
    for rr in G:
        if len(R[rr])!=5: continue
        for aa in R[rr]:
            for s in (-1,1):
                m = {r:rr,a:aa}
                todo = [(r,a),(a,r)]
                ok = True
                for u,v in todo:
                    p,q = m[u],m[v]
                    if len(R[u])!=len(R[p]):
                        ok = False
                        break
                    d = len(R[u])
                    for j in range(d):
                        x,y = R[u][(D[u][v]+j)%d],R[p][(D[p][q]+s*j)%d]
                        if x not in m:
                            m[x]=y
                            todo.append((x,u))
                        elif m[x]!=y:
                            ok=False
                            break
                    if not ok: break
                if ok:
                    assert len(set(m.values()))==len(G)
                    result.append(m)
    return result

# A preceding disk supplies every proper input tuple except, possibly,
# one 3-color equality pattern (turn 6). First try using ONLY the five
# 4-color patterns. If necessary test each possible single exclusion.
class Piece:
    def __init__(self,P,i,o,I,O,F,extra=None):
        self.G = G = P.subgraph(set(P)-{i,o})
        self.I,self.O,self.F = I,O,F
        self.extra = extra or {}
        self.V = V = sorted(set(G)-set(I))
        h = len(F)
        self.inc = {v:{j for j,f in enumerate(F) if v in f} for v in V}
        self.x = x = lambda v,c: 1+4*v+c
        self.r = r = lambda j: 1+4*len(P)+j
        self.g = g = lambda v: 1+4*len(P)+h+v
        top = 5*len(P)+h
        cnf = []
        for v in G:
            cnf.append([x(v,c) for c in range(4)])
            cnf.extend([-x(v,c),-x(v,d)] for c,d in pairs)
        for v in V:
            for p in pairs:
                if set(p).isdisjoint(self.extra.get(v,())):
                    cnf.append([-g(v)]+[x(w,c) for w in G[v] for c in p])
        for j,f in enumerate(F):
            for u,v in combinations(f,2):
                cnf.extend([-r(j),-x(u,c),-x(v,c)] for c in range(4))
        self.bans = []
        if I:
            for j,u in enumerate(I):
                cnf.extend([-x(u,c),-x(I[j-1],c)] for c in range(4))
            diff = {}
            for j,k in combinations(range(5),2):
                if (k-j)%5 in (2,3):
                    top += 1
                    diff[j,k] = top
                    cnf.extend([-top,-x(I[j],c),-x(I[k],c)] for c in range(4))
            for t in three:
                ds = [q for (j,k),q in diff.items() if t[j]==t[k]]
                assert len(ds)==2
                top += 1
                cnf.append([-top]+ds)
                self.bans.append(top)
        self.s = Minisat22(bootstrap_with=cnf)

    def test(self,t,bans):
        G,I,O,F,V,inc = self.G,self.I,self.O,self.F,self.V,self.inc
        fixed = dict(zip(O,t))
        A = {j for j,f in enumerate(F) if len({fixed[v] for v in f if v in fixed})
             == sum(v in fixed for v in f)}
        assert len(F)-len(A)==int(not proper(t))
        pin = [self.x(v,c) for v,c in fixed.items()]+list(bans)
        def witness(M,W):
            if not self.s.solve(assumptions=pin+[self.r(j) for j in M]+[self.g(v) for v in W]):
                return None
            model = set(self.s.get_model())
            p = {v:next(c for c in range(4) if self.x(v,c) in model) for v in G}
            assert all(p[v]==c for v,c in fixed.items())
            if I:
                ti = norm(p[v] for v in I)
                assert proper(ti) and all(ti!=three[self.bans.index(q)] for q in bans)
            bad = {j for j in A if len({p[v] for v in F[j]})!=3}
            need = {v for v in V if len({p[w] for w in G[v]}|set(self.extra.get(v,())))<3}
            assert M.isdisjoint(bad) and need.isdisjoint(W)
            return bad,need
        if witness(A,V) is not None: return 'universal',1,()
        z = lambda v: len(F)+1+v
        mc = []
        for v in V:
            js = [1+j for j in inc[v]&A]
            mc.append([z(v)]+js)
            mc.extend([-z(v),-j] for j in js)
        with Minisat22(bootstrap_with=mc) as ms:
            k = 0
            while ms.solve():
                pos = set(ms.get_model())
                M = {j for j in A if j+1 in pos}
                W = {v for v in V if M.isdisjoint(inc[v])}
                b = witness(M,W)
                if b is None or k>=400:
                    return 'blocked' if b is None else 'limit',k,tuple(F[j] for j in sorted(M))
                bad,need = b
                if need:
                    alt = witness(M,V)
                    if alt is not None: bad,need=alt
                ms.add_clause([j+1 for j in bad]+[z(v) for v in need])
                k += 1
            return 'cover',k,()

def embedding(P):
    planar,E = nx.check_planarity(P)
    assert planar
    R = {v:tuple(E.neighbors_cw_order(v)) for v in P}
    seen = set()
    F = sorted(tuple(sorted(E.traverse_face(u,v,seen))) for u in E for v in E[u]
               if (u,v) not in seen)
    return R,F

# Test whether the actual tips repair the two exceptional seed patterns.
# Rotate the terminal cap in every compatible orientation, fix each of
# the 16 tip-color pairs, and include those colors in the old rim tests.
capstats = Counter()
for code in (b'P|fJADDK@CbABGA@_X?BF?F[', b'P|fJADDK@CbABGA@_XGBF?FW'):
    P = nx.from_graph6_bytes(code)
    R,F = embedding(P)
    O = min(turns(R[0]))
    t = (0,1,0,2,1)
    ff = [f for f in F if 0 not in f]
    for j in range(5):
        seq = [(j+k)%5 for k in range(5)]
        if not cap(tuple(t[k] for k in seq)): continue
        for c,d in product(range(4),repeat=2):
            extra = defaultdict(set)
            for k in seq[:3]: extra[O[k]].add(c)
            for k in seq[2:]: extra[O[k]].add(d)
            p = Piece(P,-1,0,(),O,ff,extra)
            tag,k,M = p.test(t,[])
            p.s.delete()
            capstats[tag]+=1
            if tag not in ('universal','cover') and capstats[tag]==1:
                print("Exceptional seed cap obstruction to fixed tuple/pair:",
                      code,0,O,t,j,c,d,tag,M,flush=True)
print("Actual cap on the two exceptional seed tuples, all admissible markings:",
      sorted(capstats.items()),flush=True)

start = time.monotonic()
hist, volume, fallback, unresolved = Counter(), Counter(), Counter(), []
peak = (0,)
tested = 0
for n in range(12,21):
    count = 0
    for code in (c for c in codes if c[0]-63==n):
        P = nx.from_graph6_bytes(code)
        R,F = embedding(P)
        aut = autos(P,R)
        holes = [v for v in P if P.degree(v)==5]
        for o in holes:
            if min(a[o] for a in aut)!=o: continue
            stab = [a for a in aut if a[o]==o]
            O = min(turns(R[o]))
            for i in holes:
                if min(a[i] for a in stab)!=i or nx.shortest_path_length(P,i,o)<3:
                    continue
                I = min(turns(R[i]))
                ff = [f for f in F if i not in f and o not in f]
                p = Piece(P,i,o,I,O,ff)
                count+=1
                for t in T:
                    tag,k,M = p.test(t,p.bans)
                    hist[tag]+=1
                    if tag in ('universal','cover'):
                        peak=max(peak,(k,code.decode(),i,o,t))
                        volume['four-input']+=2**(len(ff)-int(not proper(t)))
                    else:
                        allok = True
                        for j,b in enumerate(p.bans):
                            tg,kk,mm = p.test(t,[b])
                            fallback[tg]+=1
                            if tg not in ('universal','cover'):
                                allok=False
                                row=(code.decode(),i,o,I,O,t,three[j],tg,mm)
                                unresolved.append(row)
                                if len(unresolved)<=4: print("Unresolved layer:",row,flush=True)
                        if allok: volume['single-exclusion-repair']+=2**(len(ff)-int(not proper(t)))
                p.s.delete()
    tested+=count
    print("order",n,"layer orbits",count,"cumulative strict-input histogram",
          dict(hist),"fallback",dict(fallback),"elapsed",round(time.monotonic()-start,1),flush=True)
print("Total layer orbits:",tested,"certified normalized pattern/marking cases:",dict(volume))
print("Largest completed four-input cover (size, graph6, holes, pattern):",peak)
print("Unresolved counts by (output, forbidden input):",
      sorted(Counter((r[5],r[6]) for r in unresolved).items()))
print("Cap-compatible counts by (proper rim, colors used):",
      sorted(Counter((proper(t),len(set(t))) for t in product(range(4),repeat=5) if cap(t)).items()))
```
