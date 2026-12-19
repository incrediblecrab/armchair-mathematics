```python
from pathlib import Path
from itertools import product, permutations
import base64, zlib, tempfile, subprocess

blob=r"""c-qBSeQXnD7=PaD$FAGTZljiB)!oPhG%RTXnV+zmIO&Y&1j7c2Qb3boS`dwfkig!JSxk&t{lgeAVS-T-BNQ^b1c9C`A`ufe5~Q&}I}H&<WN47-)}8NNKXz^J+AFR4rde-&Kkj+o=lA<P&+`gRklwaUj9vS2@U5!aMNsl4G{L{pCIqqlP@<P%PdMNX2MpxV-UuN-(l95qP{W{6p$Q9uX+o$fZo6}+QXbx<@YSI%(XfL^-Dg-j;q2bW?8g5QAW_fe^Mek_KC>M{{mp$X75^<7o8J6ueABNHZ(X<)0MXq3yc&7SY!7T5e?_r-Ad|Z*4m@*o%k^K*>}}VToO~O#Ea_jP!{(W(e|Zs2UBv?gmkfQO(UHO3PYaVC`OAcxHB+fI>LHhu<Ur#kAs`54s@;_|>+Y;W#qum+oTQ~?1?`M=7Y6-6EA*LjYuHT#WFTMI!lDp2wSF(O?wow$w6z3srKXL!j4<nfW`HdSp$l`zzp|U$#ItjKqUTNJ^>R`V77u+AJWpy0o|=x)U)POM3269z;X=&BzdY~suMD{V8owbF#k1_D2RRZlp-<_7anS0sQ(fm|JF~GI#xL?G%s>3;IWiC{z3NLj2o<;f(&ctJQr@TS4rNk@ndW?!xQD=%HAb5do8#=>USv#A@R^_39)~E&mU8jzei!&MK{|vHuWHg*!Dw_vvkV^BjYVqt*ks<F1p_3t_2eGZ_OAOR`Lg8KCK_<&Ai7$@tLzxxtZmvhkul0KO6Qb5T~ChAO1rU=PT(uGNGQu^`OQ!8taBJ>3b^tDgg7=n*%gwZu|Qqo@{ZV7F@t-Xf=-cV$M33<VwM=&oY_PBxU@hTwU{X28@AmhXA4)1T(N1hXOOMB01%Z{)~HaEmPVOAH=rzAm}ES|!uZB;P|YAJDUeFp0>@<kHdC}N<tT?}f-{w*Qv8jP%RBaJiO&m%R*lS^G9YfV1vqWRU@Q`hjkPOxb~3>GW4pL~3#IQECC@JFAO<EqXZPQ3HL)ZPSjBT~OP(1cMTQ|0yGBm$3K}Jr1Eu8@-mgy+;#lz5%S&}EbZZBE=W9&<2#9k=>N(BO)))Sy{o6$iYZ+e@iEh^aTa~A<1eI)Yx}_WlJz{_8vR~E%3$&HFcXlWRf>WQpdL?*!<Np7&@>FUs1TXkU%)5uL3RMMOO+*Jg*Mbca<APnt>C<yP`kjRc@!{*2&fd7TxO-26q8#MLg^N~EMOvK@I01dn@E$|_7YiccVrXqoFZVzrgbo#-mZsanB0)GH1dly#9x{Rn&w}HCO64mA4rdlX#2C`1rO=Cq9KsI1D>xoA%6pvMdZ;n$YI44urR28-3*<_atYS>S)3R*09u-z4rL}W1Qj?^n8t$;(TMoE;hhaw^oa(&oh~Vghku%CQqzjB}23!cw@GZ)MIuZLeQcLniqR8vtmHho)nRe}0szwGDA@Ysqe>zt_m==+A1W5XgX(!kK>w&|mIlM{9#}t`VZn1IDqX$EJYJoD35qrWgOW|H~;*E}8gJ=l(u$8i&dV)1wMry^dh_Rd;H2_xR+E~sqcRc)^S5NFRiJy9cTT@ZFmZ*)c4j7%ry>5k?-rrFw4&~J`I%iCKud4rU{(0lNGi6gbR08^KRa`yv(Rk@DaFed-No8uzC=$5kJ$lIlHNAQhxSa*wXDwX4`zd~zN<ik~n9wfP{hkVFSjDc7)4R=|9<DbIhQ$lM`K&Ih&^cnZH_F7rIpq?Bkzz5(sg;N|Db?Tkp>q1viM>jDA_!mdy0wA0p^m_&ng)geF7Mtu#d!mZPKl_T?jplKjw~>oA~XFi{vCwK`Jr^A*^-Z~pp-kwQsVf-^h7TUvqiSu1rsvppZ3;)m%L!~IKOW>Jc8^PY(`nJuigf+*_K#0ku_5J5}tuC{q&$z=ki!N*M{iUbBC+rj}L>RE<VOGSK_Qe>)q9~+FLtP8stC0q@NRuaIZ<PLG2&<P<pM%4zh%f0$Q9TLXYMuhY1?HVt+44k6X-C)$B~+&umZk%`)ObZpfz^YZ(Vn#>({HPCpn=fef6lZ%T6{c5Lc*a<F;zJ@d%<&<>U-rsnq_gMfcD6TZnB>|8u*T#1xfg3?cwmaUQ}T9OsB59D_Z;sIl0D+L#+kE)PZG^1vfn1ZwN?>TX$H>fdXb5p==v$72C=>|Ow(UzZy2UYjAtiPpakAcdOe)F{o>F^XB4$n@)ta9bl6{AYBM|Pvr6K}GjCu-c}uV|Sg;h0Ci@N9~lcyjnzoA)`<Uq~ccpBc-8iH}s)ZLZqDZ6QD)mwKB&=k1AD8&}gTojT40spnBdIcO2H7j#?NE#P|zuTa05s2DwXN%?BJ7l!uC!&HlS<UqG&1h{<njhpR_ZrPDVJt05RTIuj!Gc?L?`VT$$s@Dpu;xzDgRc(uHcwoc2!TXMeR|wJb^OJF{!_fiXAYc9Vb&Jb^7gq0n=KO>Z`Kior<%R1Z;96H$xEe5nYdi6$bO$~9+Zr2@-(%})ubwqxA#m~QGWZAW?{ga"""
raw=zlib.decompress(base64.b85decode(blob))
assert len(raw)==72*109
G=[int.from_bytes(raw[i:i+109],"little") for i in range(0,len(raw),109)]
def canonical(w):
    names={}
    return tuple(names.setdefault(x,len(names)) for x in w)
P=[w for w in product(range(4),repeat=8) if canonical(w)==w and all(w[j]!=w[j+4] for j in range(4))]
def word(w): return "".join(map(str,w))
inp="\n".join(str(m.bit_count())+" "+" ".join(word(w) for i,w in enumerate(P) if m>>i&1) for m in G)
# Batch all choices of gadgets D,E in K5 for each A,B,C. Given compatible
# A,B,C states, D,E each have three prescribed edges. One 12-valued join remains.
src=r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct B {U a=0,b=0;};
struct T {vector<int> root;array<vector<int>,12> one;array<vector<int>,144> two;};
T ts[72];int num[4][4],rv[12];
unsigned short domainD[1728][72],domainE[1728][72];
B finalE[1728][4096];
const B all={~0ull,255};
uint64_t missed=0,probes=0,maxprobes=0,repeatedMiss=0;
array<int,5> firstMiss{};
void onepass(int a,int b,int c){
 B missing[72];fill(missing,missing+72,all);int active[72];iota(active,active+72,0);int live=72;
 long long visits=0;
 auto& ta=ts[a];auto& tb=ts[b];auto& tc=ts[c];
 for(int r:ta.root){int a1=r/1728,a2=r/144%12,a3=r/12%12,a4=r%12;
 for(int s:tb.one[a1]){int b2=s/144,b3=s/12%12,b4=s%12;
 auto& vec=tc.two[12*a2+b2];int dp=144*a3+12*b3,ep=144*a4+12*b4;
 for(int h:vec){visits++;auto *drow=domainD[dp+h/12];auto *erow=finalE[ep+h%12];
 for(int j=0;j<live;){int d=active[j];auto f=erow[drow[d]];auto &m=missing[d];m.a&=~f.a;m.b&=~f.b;
 if(m.a|m.b)j++;else active[j]=active[--live];}
 if(!live)goto done;
 }}}
 done: probes+=visits;maxprobes=max<uint64_t>(maxprobes,visits);
 for(int j=0;j<live;j++){int d=active[j];auto m=missing[d];if(missed==0){
 int e=m.a?__builtin_ctzll(m.a):64+__builtin_ctzll(m.b);firstMiss={a,b,c,d,e};}
 missed+=__builtin_popcountll(m.a)+__builtin_popcountll(m.b);
 if(a==b&&b==c&&c==d)repeatedMiss+=(d<64?m.a>>d:m.b>>(d-64))&1;
 }
}
int main(){
 int z=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)num[a][b]=z++;
 for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)rv[num[a][b]]=num[b][a];
 for(int i=0;i<72;i++){int count;cin>>count;assert(cin&&count>=64);
 set<int> seen;auto& t=ts[i];
 for(int k=0;k<count;k++){string w;cin>>w;assert(w.size()==8);array<int,4> pi{0,1,2,3};
 do{int r=0,inv=0;for(int j=0;j<4;j++){int q=num[pi[w[j]-48]][pi[w[j+4]-48]];r=r*12+q;inv=inv*12+rv[q];}
 if(!seen.insert(r).second)continue;
 if(pi==array<int,4>{0,1,2,3})t.root.push_back(inv);
 t.one[r/1728].push_back(inv%1728);t.two[r/144].push_back(inv%144);
 domainD[r/12][i]|=1<<rv[r%12];domainE[r/12][i]|=1<<(r%12);
 }while(next_permutation(pi.begin(),pi.end()));}
 assert(t.root.size()==count);mt19937 rng(37+i);shuffle(t.root.begin(),t.root.end(),rng);
 for(auto& q:t.one)shuffle(q.begin(),q.end(),rng);for(auto& q:t.two)shuffle(q.begin(),q.end(),rng);
 }
 for(int e=0;e<1728;e++){B bits[12]{};for(int d=0;d<72;d++)
 for(int k=0;k<12;k++)if(domainE[e][d]>>k&1){if(d<64)bits[k].a|=1ull<<d;else bits[k].b|=1ull<<(d-64);}
 for(int m=1;m<4096;m++){auto h=finalE[e][m&(m-1)],f=bits[__builtin_ctz(m)];
 finalE[e][m]={h.a|f.a,h.b|f.b};}}
 vector<array<int,3>> tasks;for(int a=0;a<72;a++)tasks.push_back({a,a,a});
 for(int a=0;a<72;a++)for(int b=0;b<72;b++)for(int c=0;c<72;c++)if(a!=b||b!=c)tasks.push_back({a,b,c});
 mt19937 gen(44911);shuffle(tasks.begin()+72,tasks.end(),gen);
 auto start=chrono::steady_clock::now();size_t done=0;
 for(auto [a,b,c]:tasks){onepass(a,b,c);done++;if(done==72||done==1000||done%25000==0){
 double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
 cout<<"triples "<<done<<" of "<<tasks.size()<<" full 5-tuples "<<done*5184ull<<" lower-bound misses "<<missed
 <<" repeated misses "<<repeatedMiss<<" mean prefix visits "<<probes/done<<" max "<<maxprobes<<" seconds "<<sec<<endl;}
 if(done%128==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>249)break;
 }
 cout<<"FINAL triples "<<done<<" full tuples "<<done*5184ull<<" misses "<<missed<<" first miss";
 if(missed)for(auto x:firstMiss)cout<<' '<<x;else cout<<" NONE";cout<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    wd=Path(td);(wd/"j.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","j.cpp","-o","join"],cwd=wd,check=True)
    subprocess.run([str(wd/"join")],input=inp.encode(),cwd=wd,timeout=265,check=True)
```
