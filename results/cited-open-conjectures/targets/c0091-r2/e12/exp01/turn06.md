```python
from pathlib import Path
import tempfile, subprocess, base64, zlib, itertools, time

packed = r"""c-oCPTXW(%((n8V&uksaiWQCxgg}It+Np19Dph&f-8agUvW)<Pu|2-U31NQw*DcA$<g&F7V5!wo-&@`4{UeNns9XtS?uSMGcV4Ul%NlGKy)qBujS+hXk*8iD3|L_rc+bl)E=I%0f+@g*1Wd*);5&bOM36I_0;~rkBTZ8C-l)kj6GfTD#^a-3hEWm5kFXLXWn7pwVJAe5lBZ8lgW^SE_3|PsgTnZEyf?h1Gj)$Ac4ECM30H<#ZG`!=zoB@PC;xqN+zh;>=l<eOIiLFsXTF|!a2z7VtoL9X!g^~yAnp1WuNRAv&FU*|*Z%ruI=-E(oIs4ljXx`+h$)QWt-_d%SN3@3`_5?OIF9fUL-Sw%GVv&<!}yQ5$excsjScg%%zK_cP-nU@0uZ7SL6Ky0iLfw|5>y%|*-B($^?2}7z|<JP^I~E6Wv~}T&U${5L`Ik=W{|`=Xr}McX5`a*qs+w$K1H%hH2nT5Ajh5&uFWq9C7M~_PcYO+&95E0=Z<aLtY@r~3~W+xL}djl`n<Sy$Pp1kjs`0T%{dx5ScY!@57HwH56_#E*ItyXqt|?Tm0O7Hfgu20GJx3Y`JU|gn$|o7Wl46Gm1?Fq$a%1=_4zDkd7tMEAJ3AHoUnT%2+%41H?~=T9COLG*)U{EnuL7wVgBsi{ZU`EAZiTt>`|X07q1fcnNX$MfLv(ubRm52q<qv{ty(*6$g$%C!SO_2z?&88icgz`^O#vyNWk4A?^$G0B_Yj)h`9u?2V=_}*!8pxBVkGyV#hV^hEoK58)c{+XKg?Xaf}G150}ODEBBbNq&dC5It(S>^6k}dGP7>4a7Do_!4ykz-T#9OG5mYgL{3t-GOD)nh(@YC@Ux!}+1|3q@vW#K0w0X3!}CVk<;-+tfyEkzUs@uS<=kE&O(2#(dEkxoMbbt6ctKDe%E&8(84P@}31gGcc4Wo$!L$isURfmlD9j74gKN2MTnU$q-5oB1)eui`2+`%vZJiEm_mMc4a>r6`a3rZ7E(XDJ?-J>VuhO=A*816oiou53RJvJAASlm1#!kq}AT9IlqwfWK6POv~;fpXq4ji9XjvE@BP!&3T{9G8D%uBcV(wVtBb#4Uc;fVW!NO+k^nASi$2cBZi$3&*COF73Ea_#`On}=)%Fqx4dAJZKu7d(G+;R!1d-5rN?OeZJQNPG=|1(0a;-QV76M&**LqSxbc)}+hS3uQ*6GAsUg7d~Fg9Hx-14sxl|5L8OespQ8%9MTAGJf*gfs-!}cL4YLZ!?VYti&k)Yg&vE3ibq$j47s#PFv?{m>~{kL{qZfFsdZD)l(2UEyB(+0YsbH-XE_}#uRHFncxv`u(@GUM1Syr5d}=f4-OH5zcKHtsJUPv1j#Kb<#eU1=nPEWrjQI{um)-ooGk+40INRWp9Nqnp{`WBhc);*tHagEN=W<ofyX!+WKie8y{c}@D-i{qo<2Ofl=VSQYbmli5lj96TI5lFQ&grHv?jRsZ69R50q#-Ymrg%xRgT7H<dX>wvClawLf4p3%s5vZ$V;3%Uo66i8Mv-}-2WvQ{7z3An0=rcr22~uEIXHnkw}~Ec$X~4D)fJv?X<&QVRp&ILt~QL!2~;ajP|4&n5W;x198V@U6PKnUJLJoWyPV!Oi71T2!fftEwK;#6Smk!jqV(RdMJV_UD;9uNTwjx8zARk6`)k5>fAfjH!SkgJi5HTe`}&$MhjKiU<FOpyz*s6ZAFRB>gNtH9C*%tc31}HgQCTFdFnddxns8E+vx#yvYMzU%FuQo1PjAu7&H|1W>CvVR9iCL~KoM8To11ZZdlt6>jj_wf9m&Z3=!UJ9!>gUO*USRfFi#<l0mPL0Q-FamD3cVslJbH{Q=rIBs;r1bT|6RwS$IX5#Ae!Fqv=4zE4Xz!HSWJebo>sro=r<&Mb@VYZ1&JCw66k6KOu756#MHhJQ=LNt>^H6SHgb@;lO%;X&_}22db)1$q^?$`$S1=tmf8>MM(M%@dxWy{@rxQe69sXd6_~gTcq+Mq{gj%knOS<N6P^Z3*#UTiDEKJ0xwbq5YH-&8ezc^VXy}Eng~X^Vev&lmEtswu()320yMJ1B!m~;a^`j<oYEbK6Ih7e9in&RRR-QYL+_rc25Qf*4qp8zB5@GVS7BzF5lh`bNm`(%FCB=y`~^lI6q}>7o2A@aj;=x%Dsnln9G5=p;qc5@0Q-XZ-WoAzABl{x;0sUteY58L`5TPuJ2T+Cetm`iXYdor2RL1h#hYb80gjQ08qD4p6fkV}gNq8_j(g$q5x^sa17{IRpj7y@bUCQWcBv$4qfse{py!SYkpT0Fo)6t+<eu1f13F^u4Q*IF>9FV-8TtxfpegrrKJNFQ;H0_yj`a5iz9d7>L&V07(CACBq06&#u>2e9t6-}cmM(_HB(!Rg{CcY$evxNSmzgx!ieR5>FmO%%W+n5Uz-wsa<;8LYX+mmMK$B?5?3#%{Wl3lVy`TsyL1lEVlQPpSVZouk(v8xE2P)Oiq}n~u8%GY2-p)m>NO#Y;3IeGykIv`}(gM&&je*)^pNFInv_{aHHRY_5zv4;*1(wxb1SJz!e7>6IA2lL<Qw`uAChyC=0QaKH$lZPZN0xfXD{8Vp4{+aa^V@Al)dAxMt!B9gd<WhC9oPZkH6`Wne{=(RXX-)ICCUV8+(U8@sTN9A8`4+>RJU@)exvY0D!f5c+JW>9=3W#8cc``j8EY2Zru0*sHT=m>Yg$>3N)YtHu(@)f^F#kApnj3(nu=tlX?>G&c;wD52}LXR`yM#Ctkimjbfc_{O(@S~j;?eT3E#AGmHVa}Z;NGIP4&}E#jsje5Qa{MmyyfU&RDnns(6172c8r;ps!v(xY;&R<d+;)gszep8|1S;6j(dVAp}^_c!MvXBZThj3I5v02>GsX`3zBO+BD6=B$GWfvQWEyq#{#)(eHnetLI`uIes1_nc$9nC08{SpR4`MXMUgiZ##CM$ZJgY>QGpWh&-fe-X%?FS-uU2cO3}a6Ho&o;sWI&QaCvW`D$GwJwd&9@qE!lC4ahL?MaDt=1<3%jKankK53t0nq8j@M02hfy^yTm$6-!n2Zm*C$j?#eYho<K%I?xFLI}{-BQBnmo)}Vj)ng18tclU%W%jg26Ka#s{h||%g^WfH_pbR4N{j9pDxy`2!l;($T4gGxdGQY2Z_z)h@8l6@UF_WDzB#DV|LyJ|J{0awuA&^D$#$7*3Y}~E{dYjzp$>hw<jN;0OeZ$ADZYmhcJVmYgW3ZwKzuUZ*5-G7cMY~)W<V7_by*Hk5EtO5^y^=?Gl`;Ff4)+)jPr04ixt#cuo?ddKC({6<ioYPC7i1}7fH&VYJ#~6dISZ^O@|@}=452WkgH|jheh6WOs!2Eut|Jj4|Rp?)b&yE;Z<dsrh2woEOuC4qBC2TJdRI*q{SOj6=4#LG)@?rI3pbdvzpJ%$+ZNN3t41a=RplF^Le%jB>z`eFsxJogsl|IMKPC^Y9><Efr&bW77a@y=sM^Pb!K#WLvQRE9orL|j-8S1sAgmzCr`0L98qUPCsRP4($Qo{$D=77-`qAOWX#7bo^xl)Vhe+`r=FCUZh_8CY|{p5Cd~MHO#U9imE3vUHo{f?ZVM<efp!d*+SUWdvW8Zns-CEvDLEbrXEqz%8d<zC$2LClY|Hf;`k0S*0~%>6kg#Lyu)YH%$T-jlHHSlC8_qejGNFlzhWtWaU&F;20J4y7cK>N?c`M5@tj`sddP0iT6Ot+e!Lah>e1KQ!mR6mUWGTmCMJOx!>BYU3f@7xh2}_$N9OH${wn^^57Y8`_We&9$f1$89)u|r6Vi3mCN*Nib4y4~#iVTvnn9sld-;am?{L}af)i6x(3n2@&8|lu<W~O6n+srHd_0#zr)E#NMTAATrL)*4Fw;Nh%mTZ9Gyh~2<sJuX*(LJKG$~m|s@iXD=k&HevFAoPVd&ZOEPfx`2<{+|m*o#9|7@S=dvRCi_0j;pihX"""
prior = r"""
1cdddfdefff7ffff7ffff 7feffffdffffffffffffff Q@??W[?CK?ODW?S?oA@@@@A@G?G 2 0
3fe1ff0ffff7ffff 7fffffffffffffffffffff QI???]_cGS?pO?K?_?OG@_?CG?g 12 0
1c1ddc6ec3f7e3f37fc7c 3bc3dfc6ec3ffe3f3ffc7c QF??W]_WG?G???@A_@_?T_?_GCG 10 1
ddd5fdaffd7bf7e7dc78 7efff7fdbffdfbf7efdc78 QA??G]__H?E@Q??_g@?_`A?QC?G 17 0
1c1ddc3ee3f7e3f37fc78 7fc3ffc3fe3ffe3f3ffc78 QJ???[_cC?ODA_@__EAO???KCGG 0 0
1d9ddf7efbf7fbfb7fc7c 7ffbfff7ffbfffbfbffc7c QF??W]_WG?G@_A??__G?P??SGCG 17 2
1ddddfdefff7ffff7ffff 7fffffffffffffffffffff QJ???[?CGGODA_@_oA@@@_A@G?G 0 1
1ddddfbefff7ffff7ffff 7ffffffbffffffffffffff QJ??W[_cC?OD?KO?@?GG@?AC?BG 17 3
1ddddffefff7ffff7ffff 1fffffffffffffffffffff QJ??W[?CG?OD_C_?_`AO@?AO__G 8 2
1c1ddc7ec3f7e3f37ffff 1bc3ffc7ec3ffe3f3fffff QA???]_cJ?C@A_@_o?AO@@?GOCG 3 2
15dddfbefff77fff00000 7d7ffffbfffff7fff00000 QA???]_cJ?C@A_@_o?AO@@?GOCG 9 1
1dddffefff7ffff7ffff 7fffffffffffffffffffff QF??W]_WG?G@_??A_@O?HA?CC@G 10 3
15ddd7febff7ffff7ffff 7fffffffffffffffffffff QAA??]__@?E@A_@__EAO@OA?OOG 14 1
1c1df8efc771fff703f3 7c3c3ff8ffc7f1ffff03f3 SwDW@?A?o?@??A?B?K?@`?@_?BGCOC_?C 19 0
""".strip()
generator=zlib.decompress(base64.b85decode(packed)).decode()
assert "reps.insert(r).second&&n==18" in generator
generator=generator.replace("reps.insert(r).second&&n==18","reps.insert(r).second")

join=r'''
#include <bits/stdc++.h>
using namespace std; using B=__uint128_t;using H=uint64_t;
struct Rel{B f,u;};using Row=array<B,7>;
int F[]={4,3,63,92,99,107,115,123,124,127};
int U[]={4,3,127,92,99,107,115,123,124,127};
int closeF[10],closeU[10],missing[128],idx[46656],w[12];
int typ[256]; long long partitions[2]{};
Row primitive[2][7][7][87], table_[2][10][10][87];
vector<Rel> shores;vector<string> labels;
int norm(const int*s,int len,int base){int m[12],k=0,v=0;fill(m,m+12,-1);for(int i=0;i<len;i++){if(m[s[i]]<0)m[s[i]]=k++;v=v*base+m[s[i]];}return v;}
int four(int a,int b,int c,int d){int s[]={a,b,c,d};int t=typ[norm(s,4,4)];assert(t>=0);return t;}
void enumerate_(int i,int used){
 if(i<12){for(int c=0;c<=used;c++)if(!(i&1)||c!=w[i-1]){w[i]=c;enumerate_(i+1,max(used,c+1));}return;}
 int a=idx[norm(w,6,6)],b=idx[norm(w+6,6,6)];
 int x=four(w[1],w[7],w[0],w[6]),y=four(w[3],w[9],w[2],w[8]),z=four(w[4],w[10],w[5],w[11]);
 for(int p=(used>4);p<2;p++){primitive[p][x][y][a][z]|=B(1)<<b;partitions[p]++;}
}
B parse(string s){B a=0;for(char c:s)a=16*a+(c<='9'?c-'0':10+c-'a');return a;}
Row projection(int p,int x,int y,B mask){Row r{};while(mask){H l=mask;int a=l?__builtin_ctzll(l):64+__builtin_ctzll(H(mask>>64));mask&=mask-1;
 const auto&t=table_[p][x][y][a];for(int j=0;j<7;j++)r[j]|=t[j];}return r;}
int state(Row const&r,B b){int m=0;for(int z=0;z<7;z++)m+=int(bool(r[z]&b))<<z;return m;}
int main(){
 fill(typ,typ+256,-1);string types[]={"0011","0012","0110","0112","0120","0122","0123"};
 for(int i=0;i<7;i++){int v=0;for(char c:types[i])v=4*v+c-'0';typ[v]=i;}
 for(int c=0;c<10;c++)for(int j=0;j<7;j++){
 auto s=types[j];int k=four(s[2]-'0',s[3]-'0',s[0]-'0',s[1]-'0');
 if(F[c]&(1<<k))closeF[c]|=1<<j;if(U[c]&(1<<k))closeU[c]|=1<<j;}
 for(int m=0;m<128;m++)for(int c=0;c<10;c++)if(!(m&closeF[c]))missing[m]|=1<<c;
 int k=0;for(int i=0;i<46656;i++){int a[6],v=i;for(int j=5;j>=0;j--){a[j]=v%6;v/=6;}
 if(a[0]!=a[1]&&a[2]!=a[3]&&a[4]!=a[5]&&norm(a,6,6)==i)idx[i]=k++;}
 assert(k==87);enumerate_(0,0);
 cout<<"proper joint equality partitions four/all "<<partitions[0]<<" "<<partitions[1]<<endl;
 for(int p=0;p<2;p++)for(int x=0;x<10;x++)for(int y=0;y<10;y++)for(int i=0;i<7;i++)if((p?U[x]:F[x])&(1<<i))
 for(int j=0;j<7;j++)if((p?U[y]:F[y])&(1<<j))for(int a=0;a<87;a++)for(int z=0;z<7;z++)
 table_[p][x][y][a][z]|=primitive[p][i][j][a][z];
 string sf,su,lab;while(cin>>sf>>su){getline(cin,lab);shores.push_back({parse(sf),parse(su)});labels.push_back(lab);}
 int N=shores.size();cout<<"oriented "<<N<<endl;assert(N==1893);
 map<B,vector<uint8_t>> accept;
 auto accepted=[&](B m){auto[it,fresh]=accept.try_emplace(m);auto&v=it->second;
 if(fresh){v.resize(N);for(int i=0;i<N;i++)v[i]=bool(m&shores[i].f);}return v.data();};
 long long hist[128]{},fail[10]{},survive[10]{},direct3bad=0;map<pair<int,int>,long long> failingPairs;
 int best=9999;int order[]={0,4,10,6,10,10,10,10,8,6};
 vector<uint8_t> derived(N);
 for(int ia=0;ia<N;ia++)for(int x=0;x<10;x++)for(int y=0;y<10;y++){
 Row rf=projection(0,x,y,shores[ia].f),ru{};bool gotU=false;
 const uint8_t*p[7];for(int z=0;z<7;z++)p[z]=accepted(rf[z]);
 for(int b=0;b<N;b++)derived[b]=p[0][b]+2*p[1][b]+4*p[2][b]+8*p[3][b]+16*p[4][b]+32*p[5][b]+64*p[6][b];
 for(int b=0;b<N;b++){int m=derived[b];hist[m]++;if(!missing[m])continue;
 if(!gotU){ru=projection(1,x,y,shores[ia].u);gotU=true;}
 int u=state(ru,shores[b].u);assert((m&~u)==0);failingPairs[{m,u}]++;
 for(int s=missing[m];s;s&=s-1){int c=__builtin_ctz(s);fail[c]++;if(!x&&!y&&!c)direct3bad++;
 if(u&closeU[c]){survive[c]++;int nv=labels[ia][1]-64+labels[b][1]-64+order[x]+order[y]+order[c];
 if(nv<best){best=nv;cout<<"SURVIVOR "<<nv<<" A"<<labels[ia]<<" B"<<labels[b]<<" decorations "<<F[x]<<" "<<F[y]<<" "<<F[c]<<" derived "<<m<<" "<<u<<endl;}}}}
 }
 cout<<"four-mask histogram:";for(int m=0;m<128;m++)if(hist[m])cout<<" "<<m<<":"<<hist[m];cout<<endl;
 cout<<"four/unrestricted pairs where a closure fails four:";for(auto [r,c]:failingPairs)cout<<" "<<r.first<<"/"<<r.second<<":"<<c;cout<<endl;
 for(int i=0;i<10;i++)cout<<"closing "<<F[i]<<" fails "<<fail[i]<<" unrestricted survivors "<<survive[i]<<endl;
 cout<<"three direct edges four failures "<<direct3bad<<"; cached predicates "<<accept.size()<<endl;
}
'''
t=time.monotonic()
with tempfile.TemporaryDirectory(prefix="q41theta-") as work:
    d=Path(work)
    for name,src in (("generator",generator),("join",join)):
        (d/f"{name}.cc").write_text(src)
        subprocess.run(["g++","-std=c++17","-O3","-march=native",f"{name}.cc","-o",name],cwd=d,check=True)
    proc=subprocess.run(["./generator","30000","41301"],cwd=d,check=True,text=True,capture_output=True,timeout=185)
    data=prior.splitlines()
    prior_keys=set((int(s.split()[0],16),int(s.split()[1],16)) for s in data)
    for line in proc.stdout.splitlines():
        if line.startswith("DELTA "):
            _,i,f,u,g,v,p=line.split()
            data.append(f"{f} {u} {g} {v} {p}")
            if g.startswith("Q") and (int(f,16),int(u,16)) not in prior_keys: print("additional",data[-1],flush=True)
    keys={}
    for line in data:
        f,u,g,v,p=line.split()
        assert not int(f,16)&~int(u,16)
        keys.setdefault((int(f,16),int(u,16)),(g,int(v),int(p)))
    print("orbit count",len(keys),"elapsed",round(time.monotonic()-t,2),flush=True)
    assert len(keys)==458 and (0,0) in keys
    def norm(w):
        m={}
        return tuple(m.setdefault(c,len(m)) for c in w)
    W=[w for w in itertools.product(range(6),repeat=6) if w==norm(w) and all(w[i]!=w[i+1] for i in (0,2,4))]
    assert len(W)==87
    P=list(itertools.permutations(range(3)))
    orders=[[W.index(norm(tuple(w[2*i+j] for i in perm for j in (0,1)))) for w in W] for perm in P]
    oriented={}
    for (f,u),(g,v,bp) in keys.items():
        if not f: continue
        for perm,mapping in zip(P,orders):
            z=lambda m:sum(1<<j for i,j in enumerate(mapping) if (m>>i)&1)
            label=f"{g} {v} "+''.join(str(P[bp][i]) for i in perm)
            oriented.setdefault((z(f),z(u)),label)
    print("orientation count",len(oriented),flush=True)
    lines="\n".join(f"{f:x} {u:x} {label}" for (f,u),label in oriented.items())
    subprocess.run(["./join"],cwd=d,check=True,text=True,input=lines,timeout=max(1,285-(time.monotonic()-t)))
    print("total seconds",round(time.monotonic()-t,2))
```
