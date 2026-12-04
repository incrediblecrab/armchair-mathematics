```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import defaultdict, Counter
import base64, hashlib, struct, subprocess, zlib

# Consolidated replay for ALL n<=22. Merge inverse folds from every kernel
# inventory before testing attachments. Count each canonical residual once.
# Independently verify the positive single-access game results by solving
# reachability on alternating cop-turn/robber-turn states with a work queue.
kernels = [
(162,261,522,148,296,529,896,73,82,100),
(354,1541,2314,596,1320,2577,3081,3840,149,170,210,228),
(674,2309,1546,2196,808,3089,3968,1353,1234,85,484,106),
(674,2309,1546,2196,808,3089,3968,329,1234,85,356,106),
(1442,2821,3210,1812,2472,3601,3968,597,91,234,109,118),
(682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118),
(62,961,7233,25729,43265,53761,57350,38922,21522,11298,33548,17044,8612,4696,2408,1264)]
archives = [
(13,"92eca2d61e8f1a39df6423c687f1c25124325128fd8e84702470cc4584dc1bb6",
"c-l40y$-=p7>DtHkG`Dq64BFEkV+HNxebG%qmM4NNh}Sk*<vu`1|$+Oikq-<3$>ZeRG5Exo=Jf!tVd+n@l*rh8ateDLxw$(=E~MFMW?Y0BN>T-ijj#FCt7K4`+RhrU>Oc&jKrRbCl((emjj>8SGshUiTw~W>o2>XM75#Jo0;{(nW)A7g_WyvLHw2U({xHb#oDut>g!H`a8o<TD{dmQ_GPMbb6fr2Vtb6#n&X8x{^=@x"),
(14,"7a30a240d615b8c8c7f15ea744f49919aba34e86b7ba594cd1579b6a10b0067a",
"c-nQ)O=#0#00!VM{qn!BZJH)E?Yfz?O--^@zocF5Tp0z2KNpob#J@wGt~yb4p1dv0s-4VP2aZ_~9E!M|rg-oe|99}@L57M<5d={fc=2c__;d04KJVpyJqU_R<Pq++s3iT4Y|cp|h;F@<?$<vmUegv4nJvq8OD^cSXr~#Uh86h6_l0;2i9dEt8xr^Nb5taj)*Gqg%D*OCx_sRjmZlSxP=h~C{kCN+1Z7#ahK)I?lDHGv&o_RV=P#{sJ3J?2bV+Tv8%-wmi1XYT>M6-GMDnp(GF>Msn%uNdVPT=3F6+fOU_hb34TuvdGS6m&)@OLm7*U?n^VAu*YFP8MKE5g`lEM3xtN4&HMGe9LjTqb#ifR^}=4CfqDjro22>0+L{uEg9BNnqEK~rg!7u@dBrc%)@f}SVLCuWJ+%N-L>r_QC$ix)VCDKH=KE90f2<;4tYRd_?h37DcJ8i97O9^_vTKZp;w-<*gF{*vsPs!cd-z-N(>pl^k^r49)V_8^%P7KKNuqi%=eD1y?ko~swicG-bJ6#TDkKx+qtyTYv6ua0wDIFpXhIO3U}jUAXl?E}h;F`F8cAcI=CBpqHsD>!Z^?eV~tfD$vTW-CW^(s8%B4)kuN9>VX$H{v~UR-Mt7wOjP&s6Tp*-l62_ZJBM^1!tj?X<s&$aXEQY_tHUn4b=)?Di4&i3bE0*VXfktAU~5x>110i=B^u(_K6kl4Qr?GYde2g-BL4TSIzlr{>Xi96s+d#`l?NIjWul;?dOL=uZ4@DLSPgu;=b@$ClT~wo}NWra9(MoPKXD!u&&2I78G&VOZMqitGP$M!JZ_ioI(2q>OrfvD^j+qW=%%TKSt1HlupLNpV_x$HCM|K9lj2Co!bq1vwTr{C+z0Fl850a0GmK@0q?R=fb6JQeQ_f`B26W~6Ib9V@+Y>^!iW"),
(15,"fbf9b4bcc108454a4839f75bc90c4bb24bfe2f27d0aa52b195340760cf4a37f5",
"c-nJgXjEp5Ily~B%t6{RK`KHk#K=cRd5zK*MW>h}$~6pg7@5tOqnL9V`5Oz9_>v0NBy0)TVc^3X!X3e0!_dOcT+t}qsK*%Im>Lz3rD2s&Bq8IvMkPe}30ED%Ts(T~7+QgPCrWarIm#|f^3u^t3X<Fuu*OM8?TTOsFGBWUkfN@Zj#rYA<fVW!U|ADn*+fM-EiJ8(O94TeXIy-gw}_Z<*D-Wz37Rs8wt6+HH%1nT<Zu}UuJH&`J)@)+5upauYr*W^=nizXZlhV1gN;FqMvjD$Taas#bC1OVMg~5Hf&!rxDiWTYIf7A&W?hLvfsYJ&fNp-mc8rmePq09#K!xuHqoSE&lw!`MgrLAlhG%$uxO><iFe>ml7&U}2WHJ}9`fzFqinTd<DP9uL;oQPf!DPd7fc+rnK_N%wMrSz(Jq0rXD-PxgmNJgq2{8#aJ}etpCMqs;a&z)hG?d_zP>GPRV6Hfze!yMDPr|f>rGveZyNILHurr7=*(@O}AkBcef~UlQ{{r6wUKJh<5l0~>E`~JbB%TxoJBGMDjF%ZZ6WbC$NEAo{0K)@`oB")]
for m, sha, packet in archives:
    b=zlib.decompress(base64.b85decode(packet))
    assert hashlib.sha256(b).hexdigest()==sha
    kernels.extend(struct.iter_unpack(f"<{m}H",b))

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using A=vector<int>;
int bit(int i){return 1<<i;}
int pc(int s){return __builtin_popcount(s);}
#define EACH(i,S) for(int z##i=(S);z##i;z##i&=z##i-1) for(int i=__builtin_ctz(z##i),o##i=1;o##i;o##i=0)
int degree(const A&a){int d=0;for(int s:a)d=max(d,pc(s));return d;}
A add(A a,int s){int n=a.size();EACH(i,s)a[i]|=bit(n);a.push_back(s);return a;}
bool path(const A&a,int u,int f,int l){
    if(l==1)return a[u]&~f;
    EACH(i,a[u]&~f)if(path(a,i,f|a[u]|bit(u),l-1))return true;
    return false;
}
bool bad(const A&a,int u){
    if(path(a,u,bit(u),5))return true;
    EACH(b,a[u]){
        if(path(a,u,a[b]|bit(b),4))return true;
        EACH(c,a[b]&~(a[u]|bit(u)))if(path(a,u,a[b]|bit(b)|a[c]|bit(c),3))return true;
    }return false;
}
bool free6(const A&a){for(int i=0;i<int(a.size());i++)if(path(a,i,bit(i),5))return false;return true;}
using Cells=vector<A>;
A canon(const A&a,Cells p){
    int n=a.size();
    for(;;){
        int col[24]={};
        for(int i=0;i<int(p.size());i++)for(int j:p[i])col[j]=i+1;
        Cells r;
        for(auto&c:p){
            if(c.size()==1){r.push_back(c);continue;}
            map<A,A> bins;
            for(int i:c){A t;EACH(j,a[i])t.push_back(col[j]);sort(t.begin(),t.end());bins[t].push_back(i);}
            for(auto&kv:bins)r.push_back(kv.second);
        }
        if(r.size()==p.size())break;p=move(r);
    }
    int at=-1;
    for(int i=0;i<int(p.size());i++)if(p[i].size()>1&&(at<0||p[i].size()<p[at].size()))at=i;
    if(at<0){A out(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(a[p[i][0]]&bit(p[j][0]))out[i]|=bit(j);return out;}
    int tried=0;A best;
    for(int t:p[at]){
        bool tw=false;EACH(j,tried)if(!((a[t]^a[j])&~(bit(t)|bit(j))))tw=true;
        if(tw)continue;tried|=bit(t);Cells r=p;auto&c=r[at];
        c.erase(find(c.begin(),c.end(),t));r.insert(r.begin()+at,{t});
        A s=canon(a,move(r));if(best.empty()||s<best)best=move(s);
    }return best;
}
A key(const A&a){A p(a.size());iota(p.begin(),p.end(),0);return canon(a,{p});}
bool tough(const A&a,int m){
    int n=a.size(),F=bit(m)-1,T[22][22],U[22][22],V[22][22];A N=a;
    for(int i=0;i<n;i++)N[i]|=bit(i);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(!(T[i][j]=F&~(N[i]|N[j])))return false;
    for(;;){
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){int s=T[i][j],w=s;
            EACH(b,s)w|=a[b];U[i][j]=U[j][i]=w&F;}
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){int s=F;
            EACH(b,N[i])s&=U[b][j];V[i][j]=s;}
        bool ch=false;
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){int s=T[i][j];
            EACH(b,N[j])s&=V[i][b];if(!s)return false;
            ch|=s!=T[i][j];T[i][j]=T[j][i]=s;}
        if(!ch)return true;
    }
}
// Independent two-turn retrograde solver. Only coincident positions are
// terminal, so immediate capture is not baked into the initial cop layer.
bool retro(const A&a,int m){
    int n=a.size(),sz=n*n*m,F=bit(m)-1;A N=a;
    for(int i=0;i<n;i++)N[i]|=bit(i);
    vector<char> won(2*sz);A rem(sz),q;q.reserve(2*sz);
    auto push=[&](int i){if(!won[i]){won[i]=1;q.push_back(i);}};
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int r=0;r<m;r++){
        int id=(i*n+j)*m+r;rem[id]=pc(N[r]&F);
        if(i==r||j==r){push(id);push(sz+id);}
    }
    for(int h=0;h<int(q.size());h++){
        int id=q[h]%sz,r=id%m,j=id/m%n,i=id/m/n;
        if(q[h]>=sz){
            EACH(u,N[i])EACH(v,N[j])push((u*n+v)*m+r);
        }else{
            EACH(s,N[r]&F){int b=(i*n+j)*m+s;if(!won[sz+b]&&!--rem[b])push(sz+b);}
        }
    }
    for(int i=0;i<n*n;i++)
        if(all_of(won.begin()+i*m,won.begin()+(i+1)*m,[](char x){return x;}))return false;
    return true;
}
set<A> grow(const set<A>&old,int cap){
    set<A> out;for(auto&a:old){
        if(degree(a)>cap)continue;
        int n=a.size(),avail=0;for(int i=0;i<n;i++)if(pc(a[i])<cap)avail|=bit(i);
        set<int> masks;for(int i=0;i<n;i++){
            int f=avail&(bit(i)|a[i]);for(int s=f;s;s=(s-1)&f)if(pc(s)<=cap)masks.insert(s);}
        for(int s:masks){A b=add(a,s);if(!bad(b,n))out.insert(key(b));}
    }return out;
}
struct Rel{int limit[2]={100,100};};
struct Audit{
    const A&a;int m,cap,id,d,q;A ms{0},pre,load;
    vector<vector<Rel>> rel;vector<pair<int,int>> weak;
    long long pairpass,live;
    Audit(const A&base,int ID):a(base),m(a.size()),cap(21-m),id(ID){
        int avail=0;load.resize(m);assert(free6(a)&&retro(a,m));
        for(int i=0;i<m;i++){
            load[i]=pc(a[i]);if(load[i]<cap)avail|=bit(i);
            for(int j=0;j<m;j++)if(i!=j&&!(a[i]&~(a[j]|bit(j))))weak.emplace_back(i,j);
        }
        // Do not discard saturated folds yet: count actual access, independently
        // of whether these attachments can eventually witness each ordered pair.
        for(int s=avail;s;s=(s-1)&avail){
            if(pc(s)>=cap)continue;
            A b=add(a,s);
            if(path(b,m,bit(m),4)||bad(b,m))continue;
            A g=add(b,bit(m));
            bool ok=tough(g,m);
            assert(ok==retro(g,m));
            if(ok){assert(path(b,m,bit(m),3)&&free6(g));ms.push_back(s);}
        }
        sort(ms.begin(),ms.end());
        cout<<"R "<<m<<" "<<id;for(int s:a)cout<<" "<<s;cout<<" :";
        for(int s:ms)if(s)cout<<" "<<s;cout<<"\n";
        int k=ms.size();rel.assign(k,vector<Rel>(k));
        if(k>1)for(int i=0;i<k;i++)for(int j=i;j<k;j++)for(int e:{0,1}){
            A g=add(add(add(a,ms[i]),ms[j]|(e<<m)),3<<m);
            int D=degree(g);if(D>cap||!free6(g))continue;
            if((i||j)&&!retro(g,m))continue;
            rel[i][j].limit[e]=rel[j][i].limit[e]=D;
        }
        for(d=5;d<=cap;d++)if(d>=degree(a))for(q=0;q<=cap-d;q++)if(q!=1){
            pairpass=live=0;
            if(k>1)dfs(0);
            cout<<"L "<<m<<" "<<id<<" "<<d<<" "<<q<<" "<<pairpass<<" "<<live<<"\n";
        }
    }
    void dfs(int lo){
        if(int(pre.size())==d){
            int z=count(pre.begin(),pre.end(),0);
            if(z==d)return;
            for(auto [i,j]:weak){bool ok=false;for(int k:pre)
                if((ms[k]&bit(i))&&!(ms[k]&bit(j)))ok=true;if(!ok)return;}
            for(int i=0;i<d;i++){
                bool ok=false;for(int j=0;j<d;j++)if(i!=j&&rel[pre[i]][pre[j]].limit[0]<=d)ok=true;
                if(!ok)return;
            }
            pairpass++;
            for(int i=0;i<d;i++){
                int k=pre[i];
                if(k&&pc(ms[k])+1+z+(z?2:0)>d)return;
                bool ok=false;for(int j=0;j<d;j++)if(i!=j&&bool(k)==bool(pre[j])&&
                    rel[k][pre[j]].limit[0]<=d)ok=true;
                if(!ok)return;
            }
            live++;cout<<"OPEN "<<m<<" "<<id<<" "<<d<<" "<<q;for(int k:pre)cout<<" "<<ms[k];cout<<"\n";
            return;
        }
        for(int k=lo;k<int(ms.size());k++){
            int s=ms[k];if((!q&&!s)||1+pc(s)>d)continue;
            bool ok=true;EACH(i,s)if(load[i]>=d)ok=false;
            for(int t:pre)if(min(rel[t][k].limit[0],rel[t][k].limit[1])>d)ok=false;
            if(!ok)continue;
            EACH(i,s)load[i]++;pre.push_back(k);dfs(k);pre.pop_back();EACH(i,s)load[i]--;
        }
    }
};
int main(){
    cout.setf(ios::unitbuf);map<int,set<A>> seed;int n;
    while(cin>>n){A a(n);for(int& s:a)cin>>s;seed[n].insert(key(a));}
    set<A> level;
    for(int m=10;m<=16;m++){
        level=grow(level,21-m);level.insert(seed[m].begin(),seed[m].end());
        int id=0;for(auto&a:level)Audit audit(a,id++);
        cout<<"DONE "<<m<<" "<<seed[m].size()<<" "<<level.size()<<"\n";
    }cout<<"END merged ledger\n";
}
'''
with TemporaryDirectory() as td:
    exe=str(Path(td)/"merge")
    subprocess.run(["g++","-x","c++","-O3","-std=c++17","-o",exe,"-"],
                   input=src,text=True,check=True)
    p=subprocess.run([exe],input="\n".join(" ".join(map(str,(len(a),*a))) for a in kernels),
                     stdout=subprocess.PIPE,text=True,timeout=265,check=True)
rec=defaultdict(list)
ledger=defaultdict(list)
summary=defaultdict(Counter)
opens=[]
for line in p.stdout.splitlines():
    if line.startswith("R "): rec[int(line.split()[1])].append(line)
    elif line.startswith("L "):
        m,i,d,q,pair,live=map(int,line.split()[1:])
        ledger[m].append(line)
        summary[m][d,q,"total"]+=1
        summary[m][d,q,"pair"]+=pair
        summary[m][d,q,"live"]+=live
    elif line.startswith("OPEN "): opens.append(line)
    else: print(line)
for m in sorted(rec):
    digest=hashlib.sha256(("\n".join(rec[m]+ledger[m])+"\n").encode()).hexdigest()
    print("m",m,"access-positive residuals",sum(bool(l.partition(":")[2].strip()) for l in rec[m]),
          "residual+branch ledger sha256",digest)
    for d in sorted({k[0] for k in summary[m]}):
        print("  degree",d,"(q,residuals,pair-compatible multisets,final multisets)",
              [(q,summary[m][d,q,"total"],summary[m][d,q,"pair"],summary[m][d,q,"live"])
               for q in range(22-m-d) if q!=1])
print("OPEN count",len(opens))
for line in opens[:12]: print(line)
assert p.stdout.endswith("END merged ledger\n")
```
