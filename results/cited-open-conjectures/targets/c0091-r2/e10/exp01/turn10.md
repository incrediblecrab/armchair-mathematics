```python
import base64, itertools as it, subprocess, tempfile, time, zlib
from pathlib import Path
import networkx as nx
from pysat.solvers import Glucose3

start = time.monotonic()
packed = """c-oa%S#RU85q|ftP+Y_i*Yv`&vs)k(y-51fzO)Opd2+Q2U5;t%aI7PT?f&-83`zM&(gQGPa!AhcaX2$n?+>bovnEL$Kg=G>t*V##tal{FRh_8vl9H+Dg0xk|<GX!DJ?k|U%s54ur`0BmQwQk65Fca%OQw_Gwdg^|DR@@$rQ&&+G+9&eZCddpeVk7x0S}WE{?DfYkIN**zUW0|nK@xxt2PzAtOS<SY_{ow$3;E&#*>?1egi8XoIAbc!MS%)mSVeYS~uIm@fzP(;y@Z~V)wy$>85`FjvAHKs`$MrH*wh%wfn-%(n!^xtc~lp<1(;$O#(wsyQq!XuIH$Q8_ptDJ%<}N<Pj4<h-R@SL_8+K`HG%ngt?*bdt)|qBj5kVhOy`!dTpr^Crutx64#KRmhBL@CYU3RO)wk=vK2^bHK`?1Bko{wFYn!!LARxDgC-Eurbx<jrlXPOCv>L`h{3NTgI|^bct#V~&Y!}fEYN7!pV5JC^?5iXVbjzkU}FVjz(a1tcD_M{4?TyDI!mi+TR!Upq@`<WtGe7Eq=>1Kl7<GUMVM9K91clt<#w(D{)S$(z^0aCp|@!>{OP-Wi*ifyR<LyCPsM6DBvHh$kp|0EAl{&n8G-`raNv*Gj)?1FEf(`yBMr7V2cu6S$vxiYV^qq+W)iRwIk+M|iPb0Zt)^<|eP-gqt)(1WdWY7~<7-Yk-WybtL5Tl)xB^gC0W+-5whwE~!19JuJrOz4h!7Xx;Q<fL(Sy-gb9~Qo@-fT9Cpu<x)Gm-C4_95-ZapLl6W4kKxrX(OJk6`Lb~8Tmc%|Oba^YlWaI_$*^<lYaL0IPzQcjP?jd`nW`P3=sSi_@N@W}Sv)zD+t7`{#@6Ql^eQA-SiE07qM1w;~!hZgPeP=h+bK!Ba82@w`lkKcR@sAe$1<$7QAzwXOG9dPLgo7f^x2jtKN)r7-G$8j*x8IX!plB9)eV&0W|2M#j0cPETpda#A{1z>&g3-JQ5TH5O^!uAs2(Y(%H2yUEvaB6u6^ugWyH4wF^2eKY{$1D0KF;drL@|!PT&#{HwTLrP|h3)U%S8U#lx58Eo5psvyNx;8gDdT$hdOmzJ!-HX(155J!J^p*<AMQ440ZArj?@rm;slavxE~PG9YB9%aLmm|A!Nj=J0%L{sAy6hpbVJ4l13QS!AVicR(A5QH_c?oi<R&^DdKV|ElUYoW8xkx2Z8kO`KRwxA9Y%BSyUomTndz&glU}$nF3?I@Tu9c@5SD;$@!VXHaS-ggfp<EX1Qb-xuOa9Ki3qP^0zLqm#B<P*t|4v(Ep;EkdS0q5h3LAYq%4!cC=tm>Mj}SPj_{aJ`xXLKB<0Ny@7pcvf2K8nM61W*5-a2R&6b?rgr1`2V;g!3@JB<AkJQ-O6gG9~3{v!Xo7M*D2u3piF50Hy+Gey+rkFe;_=EJ3z#k=5U0ld$zmH}zVPRBmYnRzgD+y2~kog7RlOQHC6abIzMmn6vz*l;JhZo3+&{r2Bneab;dT(_MEhvH#vN;g!WOJ(zkL7zAn>1;z!eqa95y}C$q}BE4g4#v8QsSp6BUC~a#Di0qYEWl@s?6FHqe7XK7QCx&@Uf~7pDGH)VgkCd3uW^GO~9Hng&pUETt*(2R<*q0&k!+r9#(5zcIfa`Nz_hMq8iBRG;*~RxhlqUz5Kss9nk0^*`Q~fQ74+ZKB2CHWAs>G$#5`$HX01BTmUvS;X`AwV#fr4u;%Yd5Xa)=qseSXh7&<NLm@}D=Tzz9g!GIzA5QW<Euv;1v9*x=be`mwdZ{X*F+gx|p7GA|=MOD^{?PL0qvd#6z+{8v(^s;4FR2q5aL&VXaT1<!`_ot8s-ReinC*t*WVXP1P9tds(o%mBb&nBS?>KZ2cbeS0YbI#4rcu~cR8L>EzoQEQr)M~+9f2gD#6_(7G*43n9%o@ysl}^J(<gbG?eHxHk1>qM5HvIoWJ&8V%AG9n&X@djHgb0mAHugWP${u7pxj|9v$fn(f$JFi?%jfcBZy86O#YbOPEc469(=%i;r6d9=Q?rv94GsK{>wl5xBb8Vt&i_WDt+Q*xOI!+_bD?OXDP>A-^F8C@Vc<j#RFK;_^oKnkuT-s%W{Y+y7<%?;7f-B#BjKl@;lgNL@i0wQlbc*RPl;2JMAug-~B#XGiFs<xS%=gH|Agh1$ZmjXCDH1H2XT~bM>Ro!QehOuu?<<S(V$z{R?<eFI{+jmklHz`(AuJe@^K)0?mX;8y0bTF}X8u6a8?(d!*1SxaoOa4{M!ATk8{BBQai<Wp%-p{u63fwoFX$>1tHa43189JgwD7H9NfGcKRWV^|}>^On3qT7?L^@`b~@T`dDCcnD~%hcPDQGJh-)=h&6CG3~}9>uHTt<!{qESv6di6tY^4?G-5_rxA$P-Ptqz*i{ujIo_WX?kZROS-azrDeCdt%`zu#nW8utp^rCi_=y%Jn^z7j$MZB>Jd9dTv7AahN=M0c3J>cO{jK$@Da*LfUniK*)80c;EJo<lp0{r%<8!>{$x8<OzGxR4Nw0cHXlNod}aFr!~-Wd+B%~v8*?ZAYemHR#X&*V}a`I+xSlEPqzxArJA)kQ;s=VFa1ee+Ni`a90{G3I!GzkGpiYro_G^-6xT`49`HLWXszaHgdfvC;R0ig;w@31JF^r8*(p1ST#N{>^@0%%%W_;p2N<cZT1&_WP{#VS1@%hK!UGEJ!KqpjcAmzV}_^;M!O#=YdYskdvX<{gvP5C#%;G71zF;9xnpKP1KA|er!(O;}bqLw;mpqrv<u_SqWilsm|io-!WR_FUvk`{#o>S!4>bm=V`w(J+JFcx*h@u2lj982#>)"""
src = zlib.decompress(base64.b85decode(packed)).decode("ascii")

def certify(line):
    print(line, flush=True)
    tag, residue, g6, *rest = line.split()
    G = nx.from_graph6_bytes(g6.encode("ascii"))
    assert len(G) == 24 and nx.is_connected(G) and all(d == 3 for _,d in G.degree())
    F = nx.from_graph6_bytes(b"FFqbG")
    for a,b in list(nx.bridges(G)):
        G.remove_edge(a,b)
        assert not any(len(S) == 7 and nx.is_isomorphic(G.subgraph(S),F)
                       for S in nx.connected_components(G))
        G.add_edge(a,b)
    if tag == "NO":
        eq = {p:i for i,p in enumerate(it.combinations(range(24),2),1)}
        def e(a,b): return eq[min(a,b),max(a,b)]
        C = [[-e(a,b)] for a,b in sorted(G.edges())]
        for a,b,c in it.combinations(range(24),3):
            p,q,r = e(a,b),e(a,c),e(b,c)
            C.extend(([-p,-q,r],[-p,-r,q],[-q,-r,p]))
        for v in range(24):
            t = [e(a,b) for a,b in it.combinations(sorted(G[v]),2)]
            C.append(t)
            C.extend([-p,-q] for p,q in it.combinations(t,2))
    else:
        assert tag == "HIT"
        c = list(map(int,rest[0].removeprefix("colours=").split(",")))
        assert len(c) == 24 and all(c[a] != c[b] for a,b in G.edges())
        assert all(len({c[u] for u in G[v]}) == 2 for v in G)
        def x(v,i): return 4*v+i+1
        C = []
        for v in range(24):
            C.append([x(v,i) for i in range(4)])
            C.extend([-x(v,i),-x(v,j)] for i,j in it.combinations(range(4),2))
        for a,b in sorted(G.edges()):
            C.extend([-x(a,i),-x(b,i)] for i in range(4))
        bad = [(i,i,i) for i in range(4)] + list(it.permutations(range(4),3))
        for v in range(24):
            a,b,d = sorted(G[v])
            C.extend([-x(a,i),-x(b,j),-x(d,k)] for i,j,k in bad)
        assert len(C) == 984
    with Glucose3(bootstrap_with=C,with_proof=True) as solver:
        assert not solver.solve()
        proof = "\n".join(solver.get_proof())+"\n"
    print("equality CNF" if tag == "NO" else "direct four-colour CNF",
          "clauses",len(C),"DRUP zlib/base85:",
          base64.b85encode(zlib.compress(proof.encode(),9)).decode(),flush=True)

# Disjoint, half-open intervals from the completed runs.
ledger = [
    (0,37,2375,17547186,0,0),
    (37,74,3073,15262233,0,0),
    (74,108,2384,13980001,0,0),
    (108,143,70201,13366245,0,0),
    (143,170,1121,20506398,0,0),
    (170,215,1840,13524628,0,0),
    (215,248,1689,18722412,0,0),
]
assert [sum(r[j] for r in ledger) for j in range(2,6)] == [82683,112909103,0,0]
with tempfile.TemporaryDirectory(prefix="census24-", dir=".") as tmp:
    w = Path(tmp).resolve()
    (w/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(w/"s.cpp"),"-o",str(w/"s")],check=True)
    for s in range(248,256):
        left = 282 - (time.monotonic()-start)
        if left < 4: break
        try:
            p = subprocess.run([str(w/"s"),"24","256",str(s),str(s+1)],text=True,
                               capture_output=True,check=True,timeout=left)
        except subprocess.TimeoutExpired as e:
            if e.stdout:
                print("partial residue, not counted:",e.stdout,flush=True)
            break
        lines = p.stdout.splitlines()
        tag,n,r,prefix,*cols = lines.pop().split()
        assert (tag,int(n),int(r),int(prefix)) == ("S",24,s,5691)
        row = tuple(map(int,cols))
        assert len(row)==4 and tuple(sum(z.startswith(t+" ") for z in lines) for t in ("NO","HIT"))==row[2:]
        for z in lines: certify(z)
        ledger.append((s,s+1,*row))
        print("shard",s,"FFqbG/four/unrestricted-no/hit",row,flush=True)
        if row[-1]: break

assert ledger[0][0] == 0 and all(a[1] == b[0] for a,b in zip(ledger,ledger[1:]))
done = ledger[-1][1]
f,yes,no,hit = (sum(r[j] for r in ledger) for j in range(2,6))
print("completed [0,%d) / 256:"%done, f,yes,no,hit,
      "total",f+yes+no+hit,"remaining",117940535-(f+yes+no+hit),flush=True)
if done == 256:
    assert f+yes+no+hit == 117940535
    print("through 24: at-most-four",7867321+yes,
          "unrestrictedly impossible",8597+f+no,"counterexamples",hit,
          "total",7875918+117940535)
```
