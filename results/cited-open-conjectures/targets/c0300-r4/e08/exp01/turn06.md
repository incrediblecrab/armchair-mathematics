```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
from itertools import combinations
from time import monotonic
import base64, zlib, subprocess
import networkx as nx
from pysat.solvers import Minisat22

packed = r"""c-oa&ZExE+w*H=9q4r_~F{a(fPSP|IU9{a!cQL))nQgLIzz_mil5P1#awN)0?6|*upF>iz+;-;TCa^>vl81-q{ZJ?WlV;JfiWAEZm(#pR<!m)PX#tBOd};%tuq=~89)V^>p5;f7QpRZ}e*pb3X_=0{0~KjDZG+Mrup~Sp>c?4CmKSkSB=KFD9BsQvBAFM%ld8lDD+^aixelYm!rq<%-iiveUY_4c&(e_h3UUR&3EtK^a&E0hwkr}@6`6H+H?Gp9OtZUnzK-%Llgp*^$h^IpoId`^<VbGodAHU$m5!R-OuThm=KCo|ak?s!)~DTx_1?<FIgdx~Ww6`xklwoOomh&pyi{l^PR|XC@~o7*NnR-ET%37xKOR+qH}7;<I&ng@NAp044Kv%$y>Oft(jl^}O`gWU+r~LJn0KpWwaPb%LeZIbT&^3O(0Av|t5I(}f^<5-x34+;&mtB|k^J}Ey&QTcT7Xs*W_ji)qODK%lxt!6m_9tsOOaK}<ysbOrw_Y|#pw!+OqR(i$)q#w#T>uRw3jgtEKN!&zTG-!%%j;wp38FNzUc=%E5L{ot7c1uUgcwzS81*Q2}l-V6|-a3tzyNv8dzTMT;6r}M38lBmFX0-Xh4cN@HZQ50p8N$Ef()+nuCY$pR*2aHSH;0$sq7#N0c5Ykp3A%8%wC8D3L${kyrrGVmck$sWYPMsUz+6m=J1EA2=&Ioj^F%se9R(v(tXZDS;c*0hi(WB6(_YgAf&dR(J&wOB<>aXlzBmE3thw=<`xITia!CyY98iCuvbiqlgfemE-;1D#C0*Ko6<{D|D#O`xh4wIT2vxqq9I%o|*=BpLrS$fX?<+pZ(%qDrRQF<;x_)cr*(OYg|o6ZvQH1GdLx_`<a&-k`>Jxk&n`V&xJ;dX1o!^?@izl65u4(#2doYpqc^I%m;8rxCrtfNI)A>W|D>?_W|00ldxSr$^!A=)xgZ0L1CWu$Q&Q|M%fbnTDzJBP$w<$IfQ~X_N9(MgUyY=>8E|HlL?`eo5+e*YXQmilGR#1IZ6=VGoTK(;WQG5GISX6PO%$^F^YY5Gzg68G*ffc1dQe-%ggRCS|(vZ_HP!5Gut*p>#CgHjl*c+<VuB%&rk}qKhbtev?Y&gSZ)%J0<k;e`rpNWpF{ZP{NjxF2LtZ*&)@LZ7jG{3`J0Q&OFkI9dEM{BNf@*LG_<BkrY%k8Ym)3IYpM<(j?RP80N8hgbg<{xX2ARE?V5g{yZe1hu{Yr7#y|HqBv`EnV&Fyj`pF^ja(Z+ITnk&fznYHEyJ;H}e6W}KM3a{pjXR1rbv&}lB*{E_^oj%mgtu%slXcwS^y1aI5>2zw7w^l@r?OhzYv;JW{@nPX1<tYX#f7(M>;E!;Ae%aJa*c~yD;MW47-l^S*Y~R<E6}{k6tB!|Fz0+I`lkzaY;}6<V0u<q$=nL17}<e#olQtX52%zaIVrr+FM2I8TkWpM4n-*8v-z0bi*BEpp^4)xgc#Vivl)iZ&zs?xvFB$8^xNMY2PfFDXL^PDg;5OC24T=~{e^CiRhz;hB5;*x)SqDVYo%6?V%CF1y;+ZfUdU(4f<ss^N1WEsv4M^OMbvvV^c@0)i$DRoRirQu1Sgr(`Vb~Rnl)}A5Rb+)9ETZEFQ*lcv?9if+=fP^mi#aVm!*~ZOzpJMV;jBhN6_Q<bgNBkan`#ZV>#?jk%sgd-e-yQ$<dK}##paRz}=XA=^dQKOfRaP+2>yQ5U!ms$Pu(#BfS7H-6jrWLj0ikwV(M+UdCiYznLT;<12B-7aSIc_bip8^DD}Yk}NK%IqFkyeQ1X9eAK@r??JQDrj31WfibFctI{9}W8Lr?e{egr<U>wSE@wrOP|Gu8byjnJH5`&9VAXGjgoa&b4mohXaQdfN_q>U(S+#2Aa!0r@%m+X=0h`Oe4thFsNfDa{4E#`bogUe>)-OHlprE0Oa4AJNn4M`m$m!TGda4S1sUO;Q3d2&Aw8XnhInpqg$(Zp~_^29t6Z7hg$0F^x-WcSLwM&_#S?uVoxPEo?UReA>96^j<QGrFQV4lP+P&h`sMQa?;krPizJP9a&NSlruh_OdfO@n7aNp`|icYNs9YFSd+tIsx0rZ^Dex(8g)%eJy=c%!fj9g*W?O4_7Ur8#&4jwk-gOWLkE6bE9#@dL3uk}5U*USf+nVIQYiSUe%fghe#dbU<py1QS5f%tL0||GyP*n>%yRNcwQTYa%R?Wd3t4(q<SbkUn@N*5)i5-EspDmW7;_SW*R$PD-AHdK>C_WQ5JIc3uQ(<`76nB(mrv5Kw2^Id<<52#vr#@pMR-E7o-xq5%mw44$=|*%3SC^$zN}*LpuUDVpSAXWW&H$0|RRf%b6<zg82{Ga0B%UDl=%BXB+cbTICk;YPRqQX788zGEXFC?h{siGjA?#xx>fm`aJRFx=EBYlQml`8gJ%`Y!U_BC%Iikm`l{JX%=ufSI+ZJ>c$=pk?w~69$rHnH+cvx+Lh5rnUqL5tTIxgL0I|IO@&RBz7DlT9u!rGAmC<m?^hamnjaB1>V&$SHX=@9(bdw;#8F(KXaTIQtQBd@^eCW=G0O2wEX$+Fzlbn@psZc(gEN)m~{}e`!4z(!a?i!zboz7>nK)@HCm1;5<h7QcTh0S^Q9G!mqOacUl9!u+_e@8aT>#KU!WXw%4f;gwL@(Q(_cqulyFcktIPYosRUkN4QntN;SjC^p2HH;80e}IQF1k<bzH}_7K`k)A^g_5H@T;`^|rRy!XoaqDXmB8BlHK_WzgOeAEZhoWa39l_!sNfp}u=461r+pEK&CktF)vG1l7)xB*ws3{BHQK_9Qznjm|;CF!PCH)|lfcq9{d028|cnkqyv+ZunX${MNrgTDcYC2GI`iuYmhsYi@Y^Ne0kOO?_RGgVpsuLxgthjf69DO4h+sGG9?+mZ-~ud@W01mb@)(6`~#+9Km(zJ<QT&;?O*;$+rli)U&(v^ytx5!Hv`rYsbt}$|4`qC?R$6N?Uvzds00K197vom0RP|R*sXK9qn)0(Q+cR>+-M9V}8RYx^kogDy+6m!>9t7K^6a>sQMh-0y2Y2sr+7FqZLUQ%|^(2`WKf0Ux&+)%Ba#z0Z<0&+b8G@G2qyGue9}I4Pw9Jyhfsf!0>uFbgsH7bk|08-m2L24GhrgD;OPvw}!=#P{@V@7TO~0x}Kt7OF8rY=er*J;j6~i=<5Su(`4E7A}^|>k}s$jo(W1)hr;DEU-UV;1A3^Idz3e5XL?yXQ!Iy%)Eq;Qp~Nmw`Q2O_Wuw)_wVK2ZCwE&XFX&)+*xhaLOmBxQGic@2f8ZqAu79(q9+}sTRxw`j4X@Vgq~N7Y)+OkBZ^@^%$&PC;(7zm(`BLRTe>e@IY2(<gr_OZB_*a+)zky{C<COZ6&+#gX$l8H=o4So~sP;u4elp=DmrXhBm89h*4nd?48dO!T_B@hQUmk`ehLr!KK796#@u+Vdjb04io?TzSe>UC0^|`q!({6ZzV(@TIE6!KE%IF>?iLHBPJWr>i_%pmZt3Bu>M3|(FwZ7eJ1>Df7@0oXRi~FwY{b_V>?x5<B&bI<Pqm;CbKHxahULCa&cxV)PR&BcQWqST0`jdm)9+Ri1z$oCS-CN&(@b-J7)asV;4YHFKnRK`CfJ$QFJ=7MZbl>bmJIsczZO_^_l`{zSK@CyvI0pF(v&+QU(9IN7hiI)s15`4B$8A(u9}EG-RxI|f&g$T@(?fzZn>HX(k$C7Nn<kWLeBVi>mM-?*Aa&TaBpiEjZ;~#T4&C*sdu-^Is<988PXf|Vd*IeYtF5_1J6DvfY6?6RIX6j>PM#dS-z<M<{Kf}eIq(Gpz2J}FG|wvaR9x3It;4iX^&ovp;pb<=kNSc%(KUm*cuC@E(p<fSDo~D_l>UYD0g18wfzo2;eH>*8CE6+@_Vz#4mJ3~5n#B~(a&l}cq3}MC=T)BWv4#g;JJ+311^^9Nd6VPXhs=6nN*~ik<?~JuZT!6;>PUoNm3dBBE605j3zUB!Mo%aRbey<Ay8rI^J+`KUqx5`Yy7h!ohOkV8NZ9UCJfUiYO9wm0x{TSY+!Zr!{$wAR89gKM&i?kEPmm&s!+tvbZQ@77{6Sq)&`i5a&$?usBWXjoiwY`wuFEKh9KJaE$!VgWon~uV+dn<mwtX(Meq0CLx@ud%@GfopaY(niApFB9t4JZT4T)7bJ_XmbsL^LVis61oO<+2MnYC^gqw5cCJ&71yL3lGUJMCY*?nKRp3#IZ=UP<47`SCyR{`dFKAFW60rSCriU{xDxW)-!mv7yGAnrdJ4UR|k^mDbDe{AHFXhpAD2q<U6e#A8YKr2*)RDM0v3B|Sri1szVLOzvihq6Dv_W9ey;UZ*>8f-X|~W#da`UMsIzg{i)^4vT5T>7&KzDViJo-HOr~eO(|znWqkoK>rzE<}E-UfLYoC3;@W4d(n+w_2H|l@iMWN=_-{pXQJnvt72EV0VJ3DE9~_(TxA$P-9^hhT3lae`2+S>bHEVgDVqD)dPQ6np-l74*ZT~ezd+SRdfHPTJso|Gd$=?gbbGHp#m&-Ef;#v&$`O$QWl$a-g=_P@ERDr7H|d&}#{Mit?j8F__k!^G$T^v>4vk61r!;qK;`1nt1O54}5SpU;i(tkF%4lSP<Q$nf9+ahbWN}mw|7I<msbS6}Q@p9umfauLy|d7%2N2!&OtfITY}OI?J>%HbLGOD?T~YU*(J=(h23u&4sIQ@>e5MlR1+m3w+RI=6@vpBpceh{u_3`UJKmYsV->jIYG3`v+sr47xU)?CpTN;fdOh6Cb5?MME5r~uOQ;4<bQQ}ViZqcLL65eVqda_7)tUlK0Y<+)H8_D~3Hy{2EjWrZli=@bs<y{eG6m0-q=54~5wHEHH^J_9EI(I)%h9(BDt{T`t!LnT5MerKwBu!!(Bl=G)8p<bk@UIcd<q9S*?@(2gGy_MY;W(wQEaQq4^)8wv(W0zYG@i|9SX;YVp!G(x2Z`=~0mA!w`T"""
base = zlib.decompress(base64.b85decode(packed)).decode().split("int main(")[0]
old = "assert(pc(sol[i])==1);C[i]=pal[ix(sol[i])];"
assert old in base
base = base.replace("U verify(bool show)", "U verify(bool show,const B* more=nullptr)")
base = base.replace(old, "if(more)C[i]=more[i];else{"+old+"}")
extra = r'''
constexpr U ALL=(U(1)<<56)-1;
U table[6][7][256], rel[6][56];int masks[56];
void setup(){
 int n=0;for(int z:pal)masks[n++]=z;
 for(int z=0;z<256;z++)if(pc(z)==3&&find(pal,pal+8,z)==pal+8)masks[n++]=z;
 assert(n==56);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  int h=pc(masks[i]&masks[j]);bool ok[]={h==0,h>=1,h<=2,h==3,h==2,h==1};
  for(int t=0;t<6;t++)if(ok[t])rel[t][i]|=bit(j);
 }
 for(int t=0;t<6;t++)for(int j=0;j<7;j++)for(int z=1;z<256;z++)
  table[t][j][z]=table[t][j][z&(z-1)]|rel[t][8*j+ix(z)];
}
U support(int t,U z){
 if(!(z&(z-1)))return rel[t][ix(z)];if(t==3)return z;if(t==2)return ALL;
 if(t==1&&pc(z)>10)return ALL;
 U r=0;for(int j=0;z;j++,z>>=8){r|=table[t][j][z&255];if(r==ALL)break;}return r;
}
struct Rich{
 const Q&q;B c[26]{};int nodes=0;
 bool search(array<U,26>d,unsigned pending){
  if(++nodes>1500)return false;
  while(pending){
   int v=ix(pending);pending&=pending-1;
   for(int j=0;j<3;j++){
    int u=q.g.adj[v][j];U z=d[u]&support(q.typ[q.g.ei[v][j]],d[v]);
    if(z==d[u])continue;if(!z)return false;d[u]=z;pending|=1U<<u;
   }
  }
  int v=-1,best=57;for(int i=0;i<q.g.k;i++){
   int h=pc(d[i]);if(h>1&&h<best){best=h;v=i;if(h==2)break;}
  }
  if(v<0){for(int i=0;i<q.g.k;i++)c[i]=masks[ix(d[i])];return true;}
  U opts=d[v],b=opts&-opts;d[v]=b;
  if(search(d,1U<<v))return true;
  int group[8]={255},ng=1,keys[56],used=0;
  for(int i=0;i<q.g.k&&ng<8;i++)if(i!=v&&!(d[i]&(d[i]-1))){
   int A=masks[ix(d[i])],old=ng;
   for(int j=0;j<old;j++)if((A&group[j])&&(~A&group[j])){group[ng++]=group[j]&~A;group[j]&=A;}
  }
  auto key=[&](U a){int h=0,A=masks[ix(a)];for(int j=0;j<ng;j++)h=(h<<2)+pc(A&group[j]);return h;};
  if(ng<8)keys[used++]=key(b);
  for(opts-=b;opts&&nodes<1500;opts&=opts-1){
   b=opts&-opts;if(ng<8){int h=key(b);if(find(keys,keys+used,h)!=keys+used)continue;keys[used++]=h;}
   d[v]=b;if(search(d,1U<<v))return true;
  }
  return false;
 }
 bool solve(){array<U,26>d;d.fill(ALL);d[q.u]=1;U p=rel[q.typ[q.e]][0];d[q.v]=p&-p;return search(d,(1U<<q.u)|(1U<<q.v));}
};
int main(int argc,char**argv){
 init();setup();int d=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]),n=15-d/2;double limit=atof(argv[4]);
 auto ts=chrono::steady_clock::now();auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-ts).count();};
 vector<G>L=gen(n);U hist[4]{},miss=0,hash=0;int id=lo;
 for(;id<hi&&sec()<limit;id++){
  const G&g=L.at(id);int tr=count(g.d,g.d+n,3);if(tr>2*d||2*d>2*n+tr)continue;
  K k(g);auto fn=[&](U s,U t){Q q(k,s,t);
   if(q.solve()){hash+=q.verify(false);++hist[q.upper];return;}
   Rich r{q};if(r.solve()){hash+=q.verify(false,r.c);++hist[q.upper];return;}
   ++miss;cout<<"F "<<id<<" "<<q.upper<<" ";int nv=k.k;
   auto output=[](int a,int b){cout<<char('A'+a)<<char('A'+b);};
   for(int f=0;f<k.m;f++){
    int a=k.p[f][0],b=k.p[f][1],ct=bool(s&bit(f))+2*bool(t&bit(f));
    while(ct--){output(a,nv);a=nv++;}output(a,b);
   }assert(nv==26);cout<<endl;
  };
  k.rec(bit(k.m)-1,bit(k.m)-1,k.tri,d,0,0,fn);
 }
 cout<<"END "<<lo<<" "<<id<<" "<<hist[2]<<" "<<hist[3]<<" "<<miss<<" "<<hash<<" "<<sec()<<endl;
}
'''
var = lambda i,c: 1 + 8*i + c
vertex_clauses = [[[var(i,c) for c in C] for C in combinations(range(8),6)]
                  for i in range(26)]

def satcheck(G,x,upper):
    u,v = sorted(G[x])
    core = G.copy()
    core.remove_node(x)
    path = next(((u,a,b,v) for a in core[u] for b in core[v] if core.has_edge(a,b)), None)
    assert upper == (2 if path else 3)
    cnf = [cl for i in core for cl in vertex_clauses[i]]
    cnf += [[-var(i,c),-var(j,c)] for i,j in core.edges for c in range(8)]
    for i,mask in ((u,7),(v,7 if upper==3 else 11)):
        cnf.extend([[var(i,c) if mask>>c&1 else -var(i,c)] for c in range(8)])
    with Minisat22(bootstrap_with=cnf) as sat:
        sat.conf_budget(30000)
        if not sat.solve_limited():
            return None
        pos = set(sat.get_model())
    C = [0]*26
    for i in core:
        z = sum(1<<j for j in range(8) if var(i,j) in pos)
        while z.bit_count()>3:
            z &= z-1
        C[i]=z
    avail = 255 & ~(C[u]|C[v])
    assert (C[u]&C[v]).bit_count()==upper and avail.bit_count()==2+upper
    while avail.bit_count()>3:
        avail &= avail-1
    C[x]=avail
    assert all(c.bit_count()==3 for c in C) and all(not(C[i]&C[j]) for i,j in G.edges)
    return path,bytes(C).hex()

start = monotonic()
with TemporaryDirectory(dir=".") as name:
    w = Path(name)
    (w/"solve.cpp").write_text(base+extra)
    subprocess.run(["g++","-std=c++17","-O3","-march=native","solve.cpp","-o","solve"],cwd=w,check=True)
    for d,hi,total in ((6,7595,139449160),(2,339722,3734750),(4,49566,72631577)):
        limit = int(279-(monotonic()-start))
        if limit<5:
            break
        counts,unknown = Counter(),[]
        with subprocess.Popen(["./solve",str(d),"0",str(hi),str(limit)],cwd=w,
                              text=True,stdout=subprocess.PIPE) as proc:
            for line in proc.stdout:
                parts=line.split()
                if parts[0]=="F":
                    _,kid,h,s = parts
                    h=int(h)
                    G=nx.Graph()
                    G.add_nodes_from(range(26))
                    G.add_edges_from((ord(a)-65,ord(b)-65) for a,b in zip(s[::2],s[1::2]))
                    assert len(G.edges)*2==78-d and all(not set(G[i]).intersection(G[j]) for i,j in G.edges)
                    ans=satcheck(G,26-d,h)
                    if ans is None:
                        unknown.append((int(kid),h,nx.to_graph6_bytes(G,header=False).strip().decode()))
                    else:
                        if not counts:
                            print("SAT sample",d,kid,nx.to_graph6_bytes(G,header=False).strip().decode(),
                                  "x",26-d,"upper path (None=marginal), vertex palettes:",ans,flush=True)
                        counts[h]+=1
                else:
                    assert parts[0]=="END"
                    lo,end,a,b,miss=map(int,parts[1:6])
                    assert miss==sum(counts.values())+len(unknown)
                    if end==hi:
                        assert a+b+miss==total
                    print("d",d,"completed kernel interval",(lo,end),"of",hi,
                          "exact p=1/4",a+counts[2],"exact p=3/8",b+counts[3],
                          "LP still needed",len(unknown),"SAT additions",dict(counts),
                          "C++ checksum/runtime",parts[6:],flush=True)
            assert proc.wait()==0
        if unknown:
            payload="\n".join(f"{i} {h} {s}" for i,h,s in unknown)
            print("REMAINING_GRAPH6_Z85",d,base64.b85encode(zlib.compress(payload.encode(),9)).decode(),flush=True)
```
