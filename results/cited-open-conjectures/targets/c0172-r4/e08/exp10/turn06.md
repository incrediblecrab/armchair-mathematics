```python
import base64, hashlib, time, zlib
from collections import Counter
from itertools import combinations, product
import networkx as nx
from pysat.solvers import Minisat22

packed = r"""c-n=RZFAZ<6otR@r;hw0L~1}#w^fL{l~bB%cG?+3oYb9VXMg)%3BLfglrNcy&m&#kqbuo>{rmhO%8p#@^tai{{*$JeuF4;H!-Jl!`!7)(-{BR@W+vS?wpr|B7N>YYX4tRxYnrj-dlWBlM5gdx|Fs`aU%$;Z!wg7bn&V#5pJm+&?Ia>%`X2Ed^I}2}R#4Z13oF<!@M5+-$B=j8NpcoPT2&My+v7oW+Ge4X4UghPD;+arIo6F&tFiKFs~XvbW^-amR6c6Hg{tvpuC+E_7jNE;a|s|xDFsTIVNqi@t;OKRH!gMKs!44H`4c;Hsr448<Rs$eT3evPM#LO*VdH(g^pi3yOUdt`avTJH3%~p#@H&#SM;JGhl?HFRlh4M&nkTt{O7LQ=4<0#pa^;h29H->FVYD8}w5bg09Q$DKweiWBlcz^7I$4k8wwe;ELfkh#IY(CEb4YIRS^4Ev1%5I5x*`**$dMe|l^dS7c`v=POKjQY-Io}{UT|sUox)n(%H#-=4ek|oa+rKn^f`7qAlFt-r{xHeVjFu(KTe+-4bfOR?@AG-%rr--4d-nk9|azgfe=p+B}c@K+M?1-8(T9=bxSZ-3Z7W+Dq*KtpMnG(iB*{RM<5Fj^_gfc345&2A1iIxcY(LPpC}D`oFeGtLZ&!Knt<&M4pW3X+g-NvQ;>KS;5}h$l~FDc1)t7#f-rahmhTYn&!OlR_Y=3Cj){}oxocwMJY_=dae(#o$xxNw62pB)****GP65K$DxbeYRQ6E}5)I~=pE#V?(fEm@W}J>|9U$CF`6*0P_A&MnFPcT+C`4=(UFHG8KvmclL4sBq1y=gU`JudiNX8U<mi7V7eUDMQFUn7}u2()nvskeop(vGI#{?0@&{U`0?vo#1iZIdOOBN)GaTVSY<0^D7ps@D`m~QMHR5TNW>Z|apMtlkr72+a5XqGAzb&&WpuArNjo*esB1PSsZJ%x!1sdtX7i;|BBO^+kJknS>_bp49>YtpeR!hlT?LvJCef5?MGPCdefW4A2??f&xmUcYD)Wa~#>VcGdH>J;eOG^iV_g^v*SYN(BECvtDMA#E@8ArBI33_Ir`#Ne2xr@^qdw{4Ab$GX-NQ98mkJ}Wg5rE85OqrTqG@pDYL_D8txXeB43^!*dCX^<5GLfhY9*Xua{5IC=t+E!poKQZbtab8DF7Zv^%Llt@m8|8oDWln("""
payload = zlib.decompress(base64.b85decode(packed))
assert hashlib.sha256(payload).hexdigest() == '942dc34fc063542189c883726402447afd78e3d69deba207623538b49a3b7e9f'
codes = payload.splitlines()
pairs = list(combinations(range(4),2))
def turns(t):
    return [tuple(t[(i*s+j)%5] for i in range(5)) for j in range(5) for s in (-1,1)]
def norm(t):
    d = {}
    return tuple(d.setdefault(c,len(d)) for c in t)
def proper(t):
    return all(t[j] != t[j-1] for j in range(5))
def cap(t):
    return len(set(t[:3])) == len(set(t[2:])) == 3
T = sorted({norm(t) for t in product(range(4),repeat=5)
            if proper(t) or any(map(cap,turns(t)))})
assert len(T)==20 and sum(map(proper,T))==10

# Automorphisms of a plane triangulation preserve or reverse all local
# rotations. Enumerate images of a rooted directed edge in both senses.
def automorphisms(G,R):
    root = min(v for v in G if len(R[v])==5)
    a = R[root][0]
    D = {v:{w:j for j,w in enumerate(R[v])} for v in G}
    result = []
    for r in G:
        if len(R[r])!=5: continue
        for b in R[r]:
            for s in (1,-1):
                m = {root:r,a:b}
                todo = [(root,a),(a,root)]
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
                    assert len(set(m.values())) == len(m) == len(G)
                    assert all(G.has_edge(m[x],m[y]) for x,y in G.edges)
                    result.append(m)
    return result

def x(v,c): return 1+4*v+c

def check_seed(P,o,O,ff):
    G = P.subgraph(set(P)-{o})
    n,h = len(P),len(ff)
    assert h==2*n-9 and all(G.degree(v)>=4 for v in G)
    def rainbow(j): return 4*n+1+j
    def good(v): return 4*n+1+h+v
    cnf = []
    for v in G:
        cnf.append([x(v,c) for c in range(4)])
        cnf.extend([-x(v,c),-x(v,d)] for c,d in pairs)
        cnf.extend([-good(v)]+[x(w,c) for w in G[v] for c in p] for p in pairs)
    for j,f in enumerate(ff):
        for v,w in combinations(f,2):
            cnf.extend([-rainbow(j),-x(v,c),-x(w,c)] for c in range(4))
    inc = {v:{j for j,f in enumerate(ff) if v in f} for v in G}

    with Minisat22(bootstrap_with=cnf) as sat:
        for t in T:
            fixed = dict(zip(O,t))
            pin = [x(v,c) for v,c in fixed.items()]
            A = {j for j,f in enumerate(ff) if len({fixed[v] for v in f if v in fixed})
                 == sum(v in fixed for v in f)}
            assert h-len(A) == int(not proper(t))
            def witness(M,required):
                args = pin+[rainbow(j) for j in M]+[good(v) for v in required]
                if not sat.solve(assumptions=args): return None
                model = set(sat.get_model())
                phi = {v:next(c for c in range(4) if x(v,c) in model) for v in G}
                bad = {j for j in A if len({phi[v] for v in ff[j]}) != 3}
                need = {v for v in G if len({phi[w] for w in G[v]}) < 3}
                assert M.isdisjoint(bad) and set(required).isdisjoint(need)
                assert all(phi[v]==c for v,c in fixed.items())
                return bad,need
            if witness(A,G.nodes) is not None:
                yield t,'universal',1,()
                continue
            def z(v): return h+1+v
            mc = []
            for v in G:
                js = [1+j for j in inc[v]&A]
                mc.append([z(v)]+js)
                mc.extend([-z(v),-j] for j in js)
            with Minisat22(bootstrap_with=mc) as masks:
                k = 0
                while masks.solve():
                    model = set(masks.get_model())
                    M = {j for j in A if j+1 in model}
                    required = {v for v in G if M.isdisjoint(inc[v])}
                    sol = witness(M,required)
                    if sol is None or k>=180:
                        yield t,'blocked' if sol is None else 'limit',k,tuple(ff[j] for j in sorted(M))
                        break
                    bad,need = sol
                    # A second exact solve is optional: get a witness which
                    # works for more masks by keeping all vertices satisfied.
                    if need:
                        alt = witness(M,G.nodes)
                        if alt is not None: bad,need=alt
                    masks.add_clause([j+1 for j in bad]+[z(v) for v in need])
                    k += 1
                else:
                    yield t,'cover',k,()

# Seed-to-layer reduction: augment any layer marking by the five faces
# incident with its missing input vertex i in the parent-o seed. These
# faces avoid O. Rainbow centers force the input cycle proper. Removing
# i and the five centers changes no remaining neighborhood outside I.
stats, tests, whole, failed = {}, Counter(), Counter(), []
peak = (0,)
start = time.monotonic()
for n in range(12,21):
    stats[n] = Counter()
    for code in (c for c in codes if c[0]-63==n):
        P = nx.from_graph6_bytes(code)
        planar,E = nx.check_planarity(P)
        assert planar and nx.node_connectivity(P)==5
        R = {v:list(E.neighbors_cw_order(v)) for v in P}
        aut = automorphisms(P,R)
        holes = [v for v in P if P.degree(v)==5]
        stats[n]['parents']+=1
        assert (10*len(holes))%len(aut)==0
        stats[n]['flags']+=10*len(holes)//len(aut)
        seen = set()
        F = sorted(tuple(sorted(E.traverse_face(u,v,seen))) for u in E for v in E[u]
                   if (u,v) not in seen)
        for o in holes:
            if min(a[o] for a in aut)!=o: continue
            O = min(turns(R[o]))
            stab = [a for a in aut if a[o]==o]
            ins = [i for i in holes if nx.shortest_path_length(P,i,o)>=3 and
                   min(a[i] for a in stab)==i]
            stats[n]['seeds']+=1
            stats[n]['layers']+=len(ins)
            ff = [f for f in F if o not in f]
            complete = True
            for t,tag,k,M in check_seed(P,o,O,ff):
                tests[tag,proper(t)]+=1
                if tag in ('blocked','limit'):
                    complete=False
                    failed.append((tag,code.decode(),o,O,t,M))
                    if len(failed)<=4: print("Strong seed test unresolved:",failed[-1],flush=True)
                else:
                    peak=max(peak,(k,code.decode(),o,O,t))
                    for role,mult,h in [('seed',1,2*n-9),('layer',len(ins),2*n-14)]:
                        whole[role]+=mult*2**(h-int(not proper(t)))
            if complete:
                stats[n]['complete_seeds']+=1
                stats[n]['complete_layers']+=len(ins)
    print("order",n,dict(stats[n]),"elapsed",round(time.monotonic()-start,1),flush=True)
print("All seed-pattern tests (status, proper) -> count:",sorted(tests.items()))
print("Certified (piece orbit, color-normalized output, marking) cases:",dict(whole))
print("Largest completed cover (size, graph6, hole, rim, pattern):",peak)
print("Unresolved tests:",len(failed),"distinct affected parents:",len({r[1] for r in failed}))
print("Unresolved by pattern:",sorted(Counter((a,t) for a,c,o,O,t,M in failed).items()))
```
