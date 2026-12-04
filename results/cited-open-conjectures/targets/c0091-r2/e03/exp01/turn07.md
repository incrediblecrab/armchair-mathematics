```python
from pathlib import Path
from itertools import product, permutations
import base64,zlib,tempfile,shutil,subprocess
import numpy as np
from pysat.solvers import Solver
from itertools import combinations

blob=r"""c-oa%TXUm25`NFGAhR_L3M6A3$CHf^Q+b$8?c+HQ`{L!KxX2E^0E4jE8Qb&Qx4R`U&Ple;R=Ge(t-k5&i+u67yhzvEOj<#bH|n!$veb2NUc!s5%8P|n#2cxqIF%Nxa5MQN;<}E11lvO8i$Z3eKMlEFdNfOU(F|sP8_Z6+$!~+namX*=Z58^pE}f3I6|;RUn{8cK&(Fy=UpIO2oHjq5nDHYKSLy#IuF5Jcw?(6O?8-c|=Igw2o@{I3A%mEn3EMAbarB4qw?UBb#Vj%77<MIPxwg`>C>(gG#=^a9--}hk_Zs2z_9b6Sr(t_yE5M9~@x~U-wa<Ivxj;GgFU8eC%z1;4qtO~{QA~&eM5?AnFM;n@1EHQCKH65v_J%|`zBj#f3&v6GN{qZ#jQE8$FKY*9mY~@(DEQKKSvQvhMIJ194s-ifjIUbPaTc?3mPb(-ma}EVY#$iT9oJn6F$H0+NMGXG0ZA?6D}geO#|sNcR&227v_arZuUCvQZmd#Z&Xct*2DWI`ZA-EJleO3%JJtDLRN7m?JPCIkHS^uo=V^33y=7tO++D9eP8q6C#|&reEqhfK9R$*P=+#FnB@h&;*J+kW1qb<Pm8e|V#7=pW$VFZ_%<D&P;f)x0TAzE71_j%j&;V}J$uk9kwUR%8$+;DUc0DYC%SA`-r0~UpVA7pmkD3NhlSjNUaAJC+d)n#4HfMa5&Iol8V%<_@-Mpjs%#NHh@EZpq-#7~Jl|=lA)};W8Q52!t7@M(b-Z`f|uDJsDB7&mJZg}lS5l{7`Kq9VzL-ao2J!MHP;}tJbq2~+%d<*dDTdpf-=&MNNybA+C_*!@+;TF&DMsBL+hr<pB70`L&Lns3Vl<{b(pYNQF`l%(jF4?UF1o11nln6l>(B@I-+qR>E5lF+&0G=vhOo56Q*6ASYTxJ6Y4n+bd6e$FR1*M#(%?mM)*GlqNXdpHxIPAe)bQ(J60HaHc=REpjL9zVHaWI$V>_G1&L?_!5_om)TuDx%<8K)Tp2P98eB0&erggJk-GLa6>e$=0R24Y+R>Mx^E9S$@AJ8V0@6d;X5ye+)UD^l0@=qON{Ik_}0%Ja<H9jV^-xIcQnr_S<;t|7mRSK$WL<>Gg%mT5Da-re0!Bd;!7HJOd?U^w5d*LuizKvC9MdqS%%>r8o7+%&Q-6u<b*%JKyiL$a}D``@g10FkA*<;xH)zrKcOM>AXdmbYOj#(f@-O>HX5dK0hnpR(gclUP${k=S4RUiUkCh5Qf1mA5;Otw|?KjJq?A1;|>0NQ@6+1@Ss!-B2JS!0b*;u6AxW+iSM#5@25BjdKdE3Zzs4_=Z;)$(UGA%2z>f52^K@U5e_24D#DewN)?A2}WMUc)V>&P|*0VVuLCqL4YIy5(N-t(ossr3Gd}f<MA9}6GB+IvIV;PQY7#sh?lFAHXw<Pw~A)+^K=p+WY=rRiSpxgqDx~dsw+^ymE^kKx)v&K%ewO)7}OF-tyn1ud9)``xC!>$Pw!c;=>|021cW)hK?DDiJy7qR4b-g3)e<Y#9dI3U3PLdL|MJ`qsooa_i?%>AXJb1)_ypv+=tV5jBn~JTMa|}I_Z^R>*@B8Pn?zn!z;iZ^Jix%rhuEr0mD3<C*YuWgz0PH=7h8T|BJNvgrR!43TTP6^I~;P2%Bq&tStc;sPOai?7(x!^9cE7eJFBa&>*gB`8P&b>DV_dUQx8C}kG;erDkz2$GVz{#P+{c(F96&|k%(#Ny3x#!L~@22A;5jTI$L#?{BfLt&KboVOzcFbMixxiPLQlD(t=52tYCvmv;_`Z;IP%@<I+J1VYr3%r%M=0++P9E7PD<+<EjQN!RY%#Q{%R+5Z}R$!+{2VHyB49j~9e0ZnkwHL26S=kiH*|2~yAwz5tTH`lE*zQ^{4R8!A(QcVdf}LiA*j*l~i-E)p5<a0AmMZvoRBN4f^>xPea=-K1+Eb{ID(8q6FuEKWA=sTKO(w?f}<WRbyp_I4LU>Ofkhx9)?CSeijQqi6^c^oNI@IQGI{2cfwX08o~Q880zIpK_Uz7#fL8wQ=PD^m^;eLUayI4CbZlBQ^na4fH$fxRC*+gn#_=U*AF+WpiE3GD_?j^;9rG0%k0x+|ebnH`VW|4+eN=1X^+WhAz*m^f$s5nmxWb2qzXI`Re$0(1gT?im?ZHC5-7b^sc*f-LBdQ_#8x+n;`KUh5L0OOyX}N!Wu=929}qV8v%jz6?NK04`lJzTmJzv?dyi>gu7E$1>0@$3peYgnxDa{2V!@$Ncer=6~sfti3$1OSFBApAwlkc&F}6Ve#q+`R>%UE^fElKAJi7(mwk<Ec<yr*5GI@q5Oa3$U3Z{cO`YmDF-FQ>_X)h5Lr*5-ja6<N=R+;mA9PKnt2K2qBX8v0dgFWV&i~?l`7#|Hjk^jl;YEPGOyOc1^8~lQxNhEQyXn$K1aNV4a?tc+!Cq5-9{-s(cVQaKnJF2%hlFBLX60VDm_*8sT*;<iR#Fywqya}Cy+xcEt+C2KW8xd}mjKsI-RCbD3~*@`=0Zz*U*N)Zs&G>E3dgWN2GiofJvI?B+;9?@O}bkw{v{BG31n@lUKO9Cw%+KY9U!|dM7!a%tRpDzB9@Rf116DxHW2Edo=ClnCUhGGfJzSscxHz~LSuMlr_SohO1Dr(Ie8m~9;K!J3z)It1*fV66@%Cmg~Ys5^Uh4m0T&e54t5{#mFQQhUl0R!RWaMv|G8`%#^7Xb@`7rrxi8@Cp#IM>aRp;OcU_ONCn}~pStBS6Q~X;1ZYPcw8HO273{6$7fHiHMYQfZ$^&g4X>rQ&9cCfX-g&L@}bPGdtb!sbiqa@I0jNo)SWu^NoN?j`{E0clotZYj?faPpYjgdi|VyA%EJz%b7Cft2$i!snKtV3rsP!Ku8z2M}q>VZ0V;0=xOpIi60lJYRO3#dIYC1jn6Aq5;cil!ujvN1V9x(EUl1fQ%=J;xQa&J(`Ei_Pj9+9Q1{%9HmhkLle_|2<o|OK2}e`w?5>3*2}RK;mdU;Bs_tdRS<zse85YzmX+Bk}e-c{`husH~n(|_c%#2IsY&N4v|^?^zY&mKXq?(8p7l_r?{T5&*O+n?SBD<#Q7!"""
with tempfile.TemporaryDirectory() as d:
    wd=Path(d); (wd/"c.cpp").write_bytes(zlib.decompress(base64.b85decode(blob)))
    subprocess.run([shutil.which("g++"),"-O3","-std=c++17","c.cpp","-o","run"],cwd=wd,check=True)
    subprocess.run([str(wd/"run")],cwd=wd,check=True,timeout=195)
    data=[int(l.split()[1],16) for l in (wd/"rel").read_bytes().splitlines()]
def norm(w):
    names={}
    return tuple(names.setdefault(x,len(names)) for x in w)
P=[w for w in product(range(4),repeat=8) if all(w[i]!=w[i+4] for i in range(4)) and norm(w)==w]
I={w:i for i,w in enumerate(P)}
maps=[[I[norm(tuple(w[i] for i in p)+tuple(w[i+4] for i in p))] for w in P] for p in permutations(range(4))]
M=[]
for r in sorted(set(data),key=lambda x:(x.bit_count(),x)):
    if any((m&r)==m for m in M):continue
    ix=[j for j in range(868) if r>>j&1]
    M.extend(sorted({sum(1<<p[j] for j in ix) for p in maps}))
assert len(M)==22959
M.sort()
bits=np.unpackbits(np.frombuffer(b''.join(r.to_bytes(109,'little') for r in M),dtype=np.uint8).reshape(-1,109),
                   axis=1,bitorder="little")[:,:868]
S=[int.from_bytes(b,"little") for b in np.packbits(bits.T,axis=1,bitorder="little")]
def cover(k):
    rem=(1<<len(M))-1
    groups=[];sizes=[]
    while rem:
        cur=rem
        while True:
            common=[i for i,s in enumerate(S) if not cur&~s]
            if len(common)>=k:break
            pool=[i for i in range(868) if i not in set_common] if False else set(range(868)).difference(common)
            j=max(sorted(pool),key=lambda i:(S[i]&cur).bit_count())
            cur&=S[j]
            assert cur
        g=sum(1<<i for i in common)
        assert any(m&g==g for m in M)
        groups.append(g);sizes.append(cur.bit_count());rem^=cur
    assert all(any(m&g==g for g in groups) for m in M)
    return groups,sizes

# Exhaustively join five lower-bound relations, ordered by increasing neighbour
# index. For a fixed first four relations, accumulate all possible fifth types.
join=r'''
#include <bits/stdc++.h>
using namespace std;
struct T{vector<int> root;array<vector<int>,12> one;array<vector<int>,144> two;
 array<vector<int>,1728> three;};
int main(){
 int N;cin>>N;assert(N<=64);vector<T> ts(N);vector<uint64_t> finalTypes(20736);
 int rv[12],num[4][4],z=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)num[a][b]=z++;
 for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)rv[num[a][b]]=num[b][a];
 for(int i=0;i<N;i++){int count;cin>>count;auto& t=ts[i];set<int> seen;
 for(int k=0;k<count;k++){string w;cin>>w;array<int,4> pi{0,1,2,3};
 do{int r=0,inv=0;for(int j=0;j<4;j++){int q=num[pi[w[j]-48]][pi[w[j+4]-48]];r=r*12+q;inv=inv*12+rv[q];}
 if(!seen.insert(r).second)continue;
 if(pi==array<int,4>{0,1,2,3})t.root.push_back(inv);
 finalTypes[r]|=1ull<<i;t.one[r/1728].push_back(inv%1728);
 t.two[r/144].push_back(inv%144);t.three[r/12].push_back(inv%12);
 }while(next_permutation(pi.begin(),pi.end()));}
 mt19937 gen(37+i);shuffle(t.root.begin(),t.root.end(),gen);
 for(auto& q:t.one)shuffle(q.begin(),q.end(),gen);for(auto& q:t.two)shuffle(q.begin(),q.end(),gen);
 }
 uint64_t all=N==64?~0ull:(1ull<<N)-1,miss=0,total=0;
 uint64_t worst=0;array<int,4> worstCase{};
 for(int a=0;a<N;a++)for(int b=0;b<N;b++)for(int c=0;c<N;c++)for(int d=0;d<N;d++){
 uint64_t got=0,nodes=0;
 for(int r:ts[a].root){int a1=r/1728,a2=r/144%12,a3=r/12%12,a4=r%12;
 for(int s:ts[b].one[a1]){int b2=s/144,b3=s/12%12,b4=s%12;
 for(int h:ts[c].two[12*a2+b2]){int c3=h/12,c4=h%12;
 for(int d4:ts[d].three[144*a3+12*b3+c3]){
 nodes++;got|=finalTypes[((12*a4+b4)*12+c4)*12+d4];if(got==all)goto done;
 }}}}
 done: if(nodes>worst){worst=nodes;worstCase={a,b,c,d};}
 total+=N;miss+=__builtin_popcountll(all&~got);
 if(got!=all&&miss<30){cout<<"uncovered "<<a<<" "<<b<<" "<<c<<" "<<d<<" fifth mask "<<hex<<(all&~got)<<dec<<endl;}
 }
 cout<<"ordered type tuples "<<total<<" four-colour misses "<<miss<<" largest witness-prefix enumeration "<<worst<<endl;
}
'''
for k in (64,128):
    G,sz=cover(k)
    print("target",k,"groups",len(G),"minima per group",sz,"shared state counts",[r.bit_count() for r in G],flush=True)
    if k==64:
        print("Portable lower-bound masks (109 little-endian bytes per group, zlib+b85):",
              base64.b85encode(zlib.compress(b''.join(r.to_bytes(109,'little') for r in G),9)).decode(),flush=True)
    if len(G)>28:continue
    inp=str(len(G))+"\n"+"\n".join(str(r.bit_count())+" "+" ".join("".join(map(str,w)) for j,w in enumerate(P) if r>>j&1) for r in G)+"\n"
    with tempfile.TemporaryDirectory() as d:
        wd=Path(d);(wd/"j.cpp").write_text(join)
        subprocess.run(["g++","-O3","-std=c++17","j.cpp","-o","join"],cwd=wd,check=True)
        try:
            proc=subprocess.run([str(wd/"join")],input=inp.encode(),capture_output=True,timeout=55,check=True)
            print(proc.stdout.decode(),flush=True)
            if "four-colour misses 0 " in proc.stdout.decode():break
        except subprocess.TimeoutExpired as e:
            print("Join not finished; partial output:",(e.stdout or b"")[:1500],flush=True)
```
