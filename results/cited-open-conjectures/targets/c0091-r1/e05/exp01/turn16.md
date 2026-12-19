```python
import base64, zlib, itertools as I, tempfile, subprocess, time
from pathlib import Path
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

packed=r'''c-lo*VRPHY4*ae^g(HvZkvX|1O3qMywtAEmhe})Z#!fT#OzQvsb^%iTl87Yk04x>@*#EU!AIGp-|7`HjKijYhzvs~TRd_2UpI70%q;OuXUt!Y?ySUBC!{*bt@p;v~kCM-^mR0z5jLxsR@Vaqk@jeC|@7n2ZE&GNRx!cI9dy5a!IKDWJt(;eJ*oFKYg7_0WyceAE4!_>YLHw3>PcN>`tMHmT{x`my#=MGe^nCJZa0ufq93^iNMwjEUak-(N;_|d-XiwvYMu+ikHk#tm%cw^Fq4E=d!SR$G9k;K@gel;Pt(^6W%S&c5j4mdNuFVsFh22Yqu(}YB>xz!U%h--tEpV7G?#w?EI_r`8<@^Mf1Hy2M#4qE9Uiw!zGEv1PL`{@I<lNMTT;<jKgkNhqivv*pDj}cfVe-dDm<`Zz`J7}>bn5gI)+gbw4<vq)8|XPpi+Eler^N*Jf%hNk*e8Xc&BwJ~88+jlg3(2eKIx0Ys}Pe~KAI}@xcyQdoW-}JN2%~@EZ<#|7=2y%F5sO@Jh8{SLm&G<KQV0E{G3ld@KBiGw6H3Uhq9XPe40yK9&7trXMUyYC%O7m@HL`D5_+FI830H?uxi>qZ7R(uvT`hMCzCw{eHakKjxl6OBw}5@<8I#Az6Lo}fS5O4!e^iMv!fh(mpl+e!mti}olDBsJU9<TV|WG1*--A<0EPqxQ>A}F_JMT*v!4N!m5=yov{QL>LheV=m`=5VSt)Q)!Tf<j5{)(;8@shm*ZJ3_+{?s5BK8JN<WrK7ulLSt?2-=oZ<&0GY7NrtE%q&A7qbR-((<}PnRyq7nyl%aXEZwj`daw0+}ENvfL20Uohu?81|*k|D8QYFi-cBjd3Q09p6Y1uGsVE#pgqmkF{Iz*3P$*~0&?%NdUz8661GCb!2TBO_foM@M)D$A)`&vn!Z1;TC?2&s*+Z*eG8334<fV9z$aSmz^v0?dqYv&;>xt!yLm7}jYDKpAf&_k-Npj`P>;y9<$XL+Id#yq~Is?!Zw%wixBf}%uk*mbo#`LTY6qJBqh9v~AAxtQF`RUf_MwM_Y<whpURqo|)@G}t)Eue%?LOO*4H8Ap*&yCe5lsmc0Q6|kFEXy-st*n_rrA4NrUNq}KD641{pYmg+?L>W%b8qU4OSfdxOdD`d<th$6$+EShmnl|$Z^10$+m^dVq0$<ivv0LvZ$)xM{sZ%m`6u+FS89nWmbS{JASAu6E`QEa=rq*9{MDI|_siYI#*4MMgqY|^DT(e>x@kKnnY8c}5#L)0j7`;ifs_MTu#re**lmO|N7zv0W%6{HHKT7KfhwzT44F-rom}MRTRfS&OUS``IR9uIbp-AAu)Hfj8qsbhGl)!}oQ&zwI1A4>l(f80)SJ0KA>Fvkm^e>4jX}e26&VNXx!rQ&7a$Y$9)+n>nCARV#OiXLtJmd!{HT%_PSmKrQth4))-1WxJl?=W0zwtv70}?^%<}0KZ$Nz5#<UivK*lMf(U62Tn({Btf-=b*Bcs2dE3Q&S?~@fd7t?4EPerxUc;YgEV%FTz95~(eoKQiFSoUZjV*$z8EE?kFKP^J<gW(zy(R7XBnl=~)#ywSvKSaY!OyFb*%o1g7JCs>*V3X8F<#5=!TWeeT#D2*O<W=mE@j<>ZV<tI5Nq$3*oK2{paR^q;9AxE$FDgg1c3Z0|zI5O&ky^xX%B-A;Y1fw@E-TNR94WoEBDE`fl&oHotOgT?3wEP#kPH=fQvgt#o7n_;{R;1=S?R?Vkwnt7WS9X|zszFJPPDD`f<G0Tt(94qm%>$tfmG}R&UpL+^>j8T<oX3SYJ;`uvn=P}ODP;Cs>p?;)Uw(D2toNICS0{x`rlC-UOG9Qxic#A;kQbZjQvgd!|0WLA&<(4I$y2R;)Id+6;i0ET+)Ml<6@f!+sHVHbt9|tzes?iQ_2T=S9`8JkcZf*5=qHYCo455B%qKfUtOMWTAq}Y-fqM_#^+r~lsMJW0|xh(Wm@vmKTti!g9hMg)ZQFNBX^&!*1i}lk9du3=rTV*H>~qQ)^4bjp(98MAjGqB7nvV;CXm%LjM1e>9aG{RwPtIj*Xf}RGMU*}l3c50d$Kc5bja>dI9^Q^ZfgiHMwIHsC3B{35i0fKiB9`@J?PzSSKuz#hz{66sgaBtD%+aY8`tjs)`dw$NCRoN8~7fL_-_Kr`Dh+4=*=$A>%u#}jF2NO{%8bw5^Lj-*LmJS*b>}i_cY7+D}^i9qzUgL#Ew@h!;&)0FN@AExXRLU?SBmxY9(u>Qa$L7Fxo?1I=9X_GfkK=h2AC+COjWRn_z@6U&9P}3sw0ailM6FEN$IAu`*sA{p5;fb(CcfL}|$%RFj$VK}#E$HqcRqR<<Pww}i7UD#n^8j8CTB;I_CB<+I$lA;y4O&2qZeK(hu4s7_%Pe5inYS#TR+_KiEI36s;+gz$C)7I0%g&`y}s+@j`R^0HCx9AdFvgAkBeC)?I8j)Hr#GZ>IUnkj-UNQ+LfN=@4I*iN)_QJfo31O8s(?scXPU8ayf$xNJ(bceId4q(x<w`q#oOp3IIZp(dfu7^uUR2TKo6$QJ|Ew&baDV_36!+<Zh6w;2FF4RpBa7-38I{<^mFZ{ypcf{hRXI#2-cT3$ReV9{CTcOGZmDA(~OAcyIK&-kg>JHU0KLqiPf$Ern*{?LyE_NFfbdI`xVm|$hb<MPA>P}-=K>R<;Yun-'''
names=zlib.decompress(base64.b85decode(packed)).decode().splitlines()
names+=r'''MWqG_cACIGC??H?S? Mw`@?c??w`ACB?B?? Mw`?_cACP@@_B??K? MWqG_cACQGC??H?K? MwoG__aCGG?`?o?S? Mw`@?cOCGW@_?o?K? Mw`?_caCOW@_?G?C_ MWqG?cOCIGCO?o?K? Mw`@?cO?g`@_B??S? MW`G_cACM?CCB??S? MWqG__ACIGCC?o?S? Mw`@?cO?w_?DB?B?? MW`G_caCU?@_?G?C_ MW`G_cACU?CCB??K? Mw`?__aCGW@_?o?S? MW`H?cOCM?@_?o?K? MW`H?cO?m?ACB??S? Mw`?_CaCGa@_B??S? Mw`?_c_CGW@_?g?S? MOrG__ACJ?CC?o?S? MW`G__aCM?@_?o?S? MWoH?cOCKGG_?o?K? MHoC?cK@M?COCO@C? MwoH?_P@?c?a?o?K? MWoG__aCKGG_?o?S? MW`G_c_CM?@_?g?S? Mwo@?_P@Gc@_@C?o? MW`G_CaCM?AGB??S? MhOL?IGC?__g?o?K? MhOD?MGC?_`_@O?K? MOrG_c?CJ?CC?g?S? MwoH?_Q@?a?a?o?K? MWq?_cACQGCCB??K? MH@K?EGBM?COCOCO? MWq@?cOCIG@_?o?K? MOpH?cOCKGK??o?K? MgOL?GoCKOAA@O?o? Mw?KOGoCIGAAAO?o? M?qL?_OCZ?G_GG?o? MP@K?aGBJ?GOCO?o? Mh?L?_GBK@G_CO?o?
O^OC?O??GP?d@C@C?W?E? O^OC?C??GP?dAO@C?a?E? O^?CQ???GP?dAO@C?a?E? O^OC?C?@GP?`AO@C?W?@G O^OC?O?@GP?`@C?o?W?@G'''.split()
assert len(names)==420
def pats(q,t=4,s=()):
    if len(s)==2*t:
        yield s;return
    for a in range(min(q,max(s,default=-1)+2)):
        if len(s)<t or a!=s[len(s)-t]:yield from pats(q,t,s+(a,))
def canon(s):
    d={};return tuple(d.setdefault(x,len(d)) for x in s)
def line(x):return ' '.join(map(str,x))
def bits(row):return int.from_bytes(np.packbits(row,bitorder='little'),'little')
def clauses(g,q,ports):
    g=g.copy();n=len(g)
    for i,v in enumerate(ports):g.add_edge(v,n+i)
    X=lambda v,a:1+q*v+a
    C=[];bad=[t for t in I.product(range(q),repeat=3) if len(set(t))!=2]
    for v in g:
        C.append([X(v,a) for a in range(q)])
        C.extend([-X(v,a),-X(v,b)] for a,b in I.combinations(range(q),2))
        if v<n:
            assert len(g[v])==3
            C.extend([-X(w,a) for w,a in zip(g[v],t)] for t in bad)
    for u,v in g.edges():C.extend([-X(u,a),-X(v,a)] for a in range(q))
    return C
P=list(pats(4));P5=list(pats(5));ix={p:i for i,p in enumerate(P)}
orders=list(I.permutations(range(4)))
pm=np.array([[ix[canon(tuple(p[i] for i in r)+tuple(p[i+4] for i in r))] for p in P] for r in orders])
ass={};A=[];plants=[]
for name in names:
    g=nx.from_graph6_bytes(name.encode());n=len(g)
    port=list(range(n-4,n))
    assert all(len(g[v])==3-(v in port) for v in g)
    for q,patterns in ((4,P),(5,P5)):
        if (n,q) not in ass:ass[n,q]=[[1+q*(n-4+j)+x for j,x in enumerate(p)] for p in patterns]
        with Solver(name='g4',bootstrap_with=clauses(g,q,port)) as s:
            row=np.array([s.solve(assumptions=b) for b in ass[n,q]],np.uint8)
        if q==4:A.append(row)
        else:
            assert all(not A[-1][i] or row[P5.index(p)] for i,p in enumerate(P))
            plants.append(bool(row[P5.index((0,0,0,0,1,2,3,4))]))
A=np.array(A); mins=[];origin=[];base=[]
for i in np.argsort(A.sum(1),kind='stable'):
    orb={bits(r):j for j,r in enumerate(A[i][pm])}
    r=next(iter(orb))
    if any((m&r)==m for m in mins):continue
    mins.extend(orb);origin.extend((i,j) for j in orb.values());base.append(i)
assert len(mins)==7116 and len(base)==419
print("independently SAT-recomputed minimal four tables",len(mins),"five-plantable representatives",
      sum(plants[i] for i in base),flush=True)
V=np.unpackbits(np.frombuffer(b''.join(m.to_bytes(109,'little') for m in mins),np.uint8).reshape(-1,109),
                axis=1,bitorder='little')[:,:868].copy()
nodes=[];leaves={}
def tree(sel):
    h=len(nodes);ids=np.flatnonzero(V[sel].all(0));children=[]
    nodes.append((len(sel),ids,children))
    if len(sel)==1:leaves[h]=int(sel[0]);return h
    target=next(k for k in (8,22,50,100,190,340,560,869) if k>len(ids))
    rem=sel
    while len(rem):
        sub=rem
        while len(sub)>1:
            count=V[sub].sum(0);eq=count==len(sub)
            if np.count_nonzero(eq)>=target:break
            count[eq]=0;p=count.argmax();assert count[p]
            sub=sub[V[sub,p]!=0]
        children.append(tree(sub));rem=np.setdiff1d(rem,sub,assume_unique=True)
    return h
tree(np.arange(len(V)))
pairs=list(I.permutations(range(4),2));inv=[pairs.index(e[::-1]) for e in pairs]
def word(p,f):return tuple(pairs.index((f[p[i]],f[p[4+i]])) for i in range(4))
di={word(p,f):j for j,p in enumerate(P) for f in orders}
literal=[di[r] for r in I.product(range(12),repeat=4)]
norm=[sum(a*12**(3-i) for i,a in enumerate(word(p,range(4)))) for p in P]
inp=[line(literal),line(norm),line(inv),str(len(nodes))]
for w,ids,ch in nodes:inp.append(line([w,len(ids),len(ch),*ids,*ch]))
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using U=unsigned long long;using Ar=array<int,3>;
struct B{
 U a[14]={};
 void set(int p){a[p/64]|=1ull<<(p%64);}
 bool hit(const B&o)const{for(int j=0;j<14;j++)if(a[j]&o.a[j])return true;return false;}
 void add(const B&o){for(int j=0;j<14;j++)a[j]|=o.a[j];}
};
struct Node{int wt;vector<int> p,ch;B m;};
vector<Node> N;int id[20736],norma[868],inv[12];vector<int> lit[868];
struct Projection{vector<int> a;vector<unsigned short>b[12],c[144];};
B R[868];int misses[2];
int avoid(int h,const B& reach){
 if(N[h].m.hit(reach))return -1;
 if(N[h].ch.empty())return h;
 for(int c:N[h].ch){int k=avoid(c,reach);if(k>=0)return k;}return -1;
}
bool rectangle(int h){
 B reach;for(int j:N[h].p)reach.add(R[j]);int k=avoid(0,reach);
 if(k<0)return true;
 if(N[h].ch.empty()){misses[0]=h;misses[1]=k;return false;}
 B possible;for(int j=0;j<868;j++)if(R[j].hit(N[k].m))possible.set(j);
 int u=avoid(h,possible);if(u>=0){misses[0]=u;misses[1]=k;return false;}
 for(int c:N[h].ch)if(!rectangle(c))return false;
 return true;
}
void proj(Projection &t,int h,int role,int cap){
 auto &p=N[h].p;int n=p.size(),l=min(n,cap);
 for(int i=0;i<l;i++){int j=p[i*n/l];
  if(role==0){t.a.push_back(norma[j]);continue;}
  for(int r:lit[j]){if(role==1)t.b[r/144%12].push_back(r);else t.c[r/144].push_back(r);}
 }
}
bool certify(Ar t,int cap){
 Projection A,B0,C;proj(A,t[0],0,cap);proj(B0,t[1],1,cap);proj(C,t[2],2,cap);fill(R,R+868,B{});
 for(int a:A.a){
  int ab=inv[a/1728],ac=inv[a/144%12],ad=inv[a/12%12],ae=inv[a%12];
  for(int b:B0.b[ab]){
   int bc=inv[b/1728],bd=inv[b/12%12],be=inv[b%12];
   int d=(144*ad+12*bd)*12,e=(144*ae+12*be)*12;
   for(int c:C.c[12*ac+bc]){
    int rd=d+12*inv[c/12%12],re=e+12*inv[c%12];
    for(int j=0;j<12;j++)R[id[rd+j]].set(id[re+inv[j]]);
   }
  }
 }
 return rectangle(0);
}
U queries=0,vol=0,passes=0;bool fail=false;
void account(Ar t,int orbit){U w=orbit;for(int h:t)w*=N[h].wt;vol+=w;++passes;}
void refine(Ar t,int orbit){
 if(fail)return;queries++;
 if(certify(t,64)){account(t,orbit);return;}
 int k=-1;for(int j=0;j<3;j++)
  if(!N[t[j]].ch.empty()&&(k<0||N[t[j]].p.size()<N[t[k]].p.size()))k=j;
 if(k<0){
  if(certify(t,868)){account(t,orbit);return;}
  printf("INCOMPATIBLE %d %d %d %d %d\n",t[0],t[1],t[2],misses[0],misses[1]);fail=true;return;
 }
 for(int z:N[t[k]].ch){Ar s=t;s[k]=z;refine(s,orbit);if(fail)return;}
}
int main(){
 for(int &x:id)assert(scanf("%d",&x)==1);for(int &x:norma)assert(scanf("%d",&x)==1);
 for(int &x:inv)assert(scanf("%d",&x)==1);for(int r=0;r<20736;r++)lit[id[r]].push_back(r);
 int nn;assert(scanf("%d",&nn)==1);N.resize(nn);
 for(auto &t:N){int n,k;assert(scanf("%d%d%d",&t.wt,&n,&k)==3);t.p.resize(n);t.ch.resize(k);
  for(int &j:t.p){assert(scanf("%d",&j)==1);t.m.set(j);}for(int &j:t.ch)assert(scanf("%d",&j)==1);}
 for(int a:N[0].ch)for(int b:N[0].ch)for(int c:N[0].ch){
  Ar t={a,b,c};if(Ar{b,c,a}<t||Ar{c,a,b}<t)continue;
  refine(t,(a==b&&b==c)?1:3);
 }
 if(!fail)assert(vol==1ull*N[0].wt*N[0].wt*N[0].wt);
 printf("queries %llu certified boxes %llu first-three volume %llu count exact failures %d\n",queries,passes,vol,fail);
}
'''
with tempfile.TemporaryDirectory() as d:
    w=Path(d);(w/'join.cpp').write_text(cpp)
    subprocess.run(['g++','-O3','-std=c++17',str(w/'join.cpp'),'-o',str(w/'join')],check=True)
    out=subprocess.run([str(w/'join')],input=('\n'.join(inp)+'\n').encode(),capture_output=True,check=True).stdout.decode()
print(out,flush=True)
for l in out.splitlines():
    if l.startswith('INCOMPATIBLE'):
        print("tuple",(lambda sel:[(names[i],orders[j]) for i,j in sel])(
            [origin[leaves[int(h)]] for h in l.split()[1:]]),flush=True)
nf=sum((1,4,25,198,1892,21434,280855));feasible=nf-3-27-264
print("fragments total, feasible, minimal ordered tuple volume, labelled fragment/port tuple volume",
      nf,feasible,7116**5,(feasible*24)**5,flush=True)

# Does the finite certificate persist under replacing a fragment by a larger
# one obtained by a rung or by a terminal-edge decoration?
P2=list(pats(4,2));base2=[]
for name in ('C}','E}GW','E{So','GxoW_K'):
    g=nx.from_graph6_bytes(name.encode());n=len(g)
    with Solver(name='g4',bootstrap_with=clauses(g,4,[n-2,n-1])) as s:
        base2.append({p for p in P2 if s.solve(assumptions=[1+4*(n-2+j)+a for j,a in enumerate(p)])})
def image(p,j):
    if j==0:
        u,v=p[:2];x,y=p[4:6]
        if x==y:return
        for a,b in I.product(range(4),repeat=2):
            if a!=x and b!=y and len({u,y,a})==len({v,x,b})==2:
                yield ix[canon((x,y)+p[2:4]+(a,b)+p[6:])]
    else:
        for y,b in pairs:
            if canon((p[4],y,p[0],b)) in base2[j-1]:
                yield ix[canon((y,)+p[1:4]+(b,)+p[5:])]
for j in range(5):
    op=[sum(1<<h for h in set(image(p,j))) for p in P]; lookup=[]
    for i in range(0,868,8):
        A=[0]
        for x in op[i:i+8]:A.extend([u|x for u in A])
        lookup.append(A)
    seen=set()
    for m in mins:
        y=0
        for a,b in zip(m.to_bytes(109,'little'),lookup):y|=b[a]
        seen.add(y)
    print("extension operation",j,"distinct images",len(seen),"without minimal subset",
          sum(not any((h&y)==h for h in mins) for y in seen),flush=True)
```
