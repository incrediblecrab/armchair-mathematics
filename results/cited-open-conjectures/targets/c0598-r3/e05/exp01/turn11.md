```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import defaultdict
from hashlib import sha256
import base64, struct, subprocess, zlib

# Complete the attachment branches for the 29 new order-14 kernels,
# including all their inverse folds that fit the order-22 degree budget.
blob = zlib.decompress(base64.b85decode(
    "c-nQ)O=#0#00!VM{qn!BZJH)E?Yfz?O--^@zocF5Tp0z2KNpob#J@wGt~yb4p1dv0s-4VP2aZ_~9E!M|rg-oe|99}@L57M<5d={fc=2c__;d04KJVpyJqU_R<Pq++s3iT4Y|cp|h;F@<?$<vmUegv4nJvq8OD^cSXr~#Uh86h6_l0;2i9dEt8xr^Nb5taj)*Gqg%D*OCx_sRjmZlSxP=h~C{kCN+1Z7#ahK)I?lDHGv&o_RV=P#{sJ3J?2bV+Tv8%-wmi1XYT>M6-GMDnp(GF>Msn%uNdVPT=3F6+fOU_hb34TuvdGS6m&)@OLm7*U?n^VAu*YFP8MKE5g`lEM3xtN4&HMGe9LjTqb#ifR^}=4CfqDjro22>0+L{uEg9BNnqEK~rg!7u@dBrc%)@f}SVLCuWJ+%N-L>r_QC$ix)VCDKH=KE90f2<;4tYRd_?h37DcJ8i97O9^_vTKZp;w-<*gF{*vsPs!cd-z-N(>pl^k^r49)V_8^%P7KKNuqi%=eD1y?ko~swicG-bJ6#TDkKx+qtyTYv6ua0wDIFpXhIO3U}jUAXl?E}h;F`F8cAcI=CBpqHsD>!Z^?eV~tfD$vTW-CW^(s8%B4)kuN9>VX$H{v~UR-Mt7wOjP&s6Tp*-l62_ZJBM^1!tj?X<s&$aXEQY_tHUn4b=)?Di4&i3bE0*VXfktAU~5x>110i=B^u(_K6kl4Qr?GYde2g-BL4TSIzlr{>Xi96s+d#`l?NIjWul;?dOL=uZ4@DLSPgu;=b@$ClT~wo}NWra9(MoPKXD!u&&2I78G&VOZMqitGP$M!JZ_ioI(2q>OrfvD^j+qW=%%TKSt1HlupLNpV_x$HCM|K9lj2Co!bq1vwTr{C+z0Fl850a0GmK@0q?R=fb6JQeQ_f`B26W~6Ib9V@+Y>^!iW"))
assert sha256(blob).hexdigest() == "7a30a240d615b8c8c7f15ea744f49919aba34e86b7ba594cd1579b6a10b0067a"
seeds = list(struct.iter_unpack("<14H", blob))
assert len(seeds) == 29

src = r'''
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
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
        EACH(c,a[b]&~(a[u]|bit(u)))
            if(path(a,u,a[c]|bit(c)|a[b]|bit(b),3))return true;
    }return false;
}
bool pfree(const A&a){
    for(int i=0;i<int(a.size());i++)if(path(a,i,bit(i),5))return false;
    return true;
}
bool connected(const A&a){
    int s=1;
    for(;;){int t=s;EACH(i,s)t|=a[i];if(t==s)return pc(s)==int(a.size());s=t;}
}
bool witnessed(const A&a){
    for(int i=0;i<int(a.size());i++)for(int j=0;j<int(a.size());j++)
        if(i!=j&&!(a[i]&~(a[j]|bit(j))))return false;
    return true;
}
// Each entry is a bitset of robber positions, indexed by ordered cop tuples.
// For each cop coordinate, intersect over that cop's moves or pass.
A trap(const A&a,int m,int k,bool full=false){
    int n=a.size(),F=bit(m)-1,size=1;A N=a;
    for(int i=0;i<n;i++)N[i]|=bit(i);
    for(int i=0;i<k;i++)size*=n;
    A t(size,F),u(size),w(size);
    for(int i=0;i<size;i++){int j=i;for(int c=0;c<k;c++,j/=n)t[i]&=~N[j%n];}
    for(;;){
        if(!full&&find(t.begin(),t.end(),0)!=t.end())return {};
        bool ch=false;
        for(int i=0;i<size;i++){int s=t[i];EACH(b,t[i])s|=a[b];u[i]=s&F;}
        int stride=1;
        for(int c=0;c<k;c++,stride*=n){
            for(int i=0;i<size;i++){
                int pos=i/stride%n,base=i-pos*stride,s=F;
                EACH(j,N[pos])s&=u[base+j*stride];w[i]=s;
            }
            swap(w,u);
        }
        for(int i=0;i<size;i++){int s=t[i]&u[i];ch|=s!=t[i];t[i]=s;}
        if(!ch)return t;
    }
}
auto start=chrono::steady_clock::now();
bool stopped=false,found=false;
bool due(){return chrono::duration<double>(chrono::steady_clock::now()-start).count()>240;}
struct Rel{int limit[2]={100,100};};
struct Audit{
    const A&a;int m,cap,id,d,q;A ms{0},pre,load;
    vector<vector<Rel>> rel;
    vector<pair<int,int>> weak;
    long long multis,completes,parked,fullchecks,nodes;
    Audit(const A&base,int ID):a(base),m(a.size()),cap(21-m),id(ID){
        int avail=0;load.resize(m);
        for(int i=0;i<m;i++){
            load[i]=pc(a[i]);if(load[i]<cap)avail|=bit(i);
            for(int j=0;j<m;j++)if(i!=j&&!(a[i]&~(a[j]|bit(j))))weak.emplace_back(i,j);
        }
        bool impossible=any_of(weak.begin(),weak.end(),[&](auto w){return load[w.first]>=cap;});
        if(!impossible)for(int s=avail;s;s=(s-1)&avail){
            if(pc(s)>=cap)continue;
            A b=add(a,s);if(path(b,m,bit(m),4)||bad(b,m))continue;
            if(!trap(add(b,bit(m)),m,2).empty()){
                if(!path(b,m,bit(m),3))abort();
                ms.push_back(s);
            }
        }
        sort(ms.begin(),ms.end());
        int k=ms.size();rel.assign(k,vector<Rel>(k));
        if(k>1)for(int i=0;i<k;i++)for(int j=i;j<k;j++)for(int e:{0,1}){
            A b=add(add(a,ms[i]),ms[j]|(e<<m)),g=add(b,3<<m);
            int delta=degree(g);
            if(delta>cap||bad(b,m+1)||bad(g,m+2))continue;
            if((i||j)&&trap(g,m,2).empty())continue;
            rel[i][j].limit[e]=rel[j][i].limit[e]=delta;
        }
        for(d=cap;d>=max(5,degree(a));d--)for(q=cap-d;q>=0;q--)if(q!=1){
            multis=completes=parked=fullchecks=nodes=0;
            if(k>1 && !any_of(weak.begin(),weak.end(),[&](auto w){return load[w.first]>=d;}))choose(0);
            if(stopped||found)return;
            cout<<"L "<<m<<" "<<d<<" "<<q<<" "<<id<<" "<<k-1<<" "<<multis<<" "
                <<completes<<" "<<parked<<" "<<fullchecks<<"\n";
        }
    }
    void complete(const A&g,int k){
        if((++nodes&1023)==0&&due()){stopped=true;return;}
        if(k==d){
            if(!connected(g)||!witnessed(g))return;
            if(!pfree(g)||degree(g)!=d)abort();
            completes++;
            if(trap(g,m,2).empty()){parked++;return;}
            fullchecks++;
            A t=trap(g,g.size(),3,true);
            if(any_of(t.begin(),t.end(),[](int s){return s!=0;})){
                if(find(t.begin(),t.end(),0)!=t.end())abort();
                found=true;cout<<"CANDIDATE rows";for(int s:g)cout<<" "<<s;cout<<"\n";
                cout<<"TRAP";int n=g.size();
                for(int i=0;i<n;i++)for(int j=i;j<n;j++)for(int l=j;l<n;l++)cout<<" "<<t[(i*n+j)*n+l];
                cout<<"\n";
            }
            return;
        }
        int i=pre[k],b0=m+1+q,req=bit(m)|ms[i],maybe=0;
        for(int j=0;j<q;j++)maybe|=bit(m+1+j);
        for(int j=0;j<k;j++){
            auto r=rel[i][pre[j]];
            bool can0=r.limit[0]<=d && bool(i)==bool(pre[j]),can1=r.limit[1]<=d;
            if(!can0&&!can1)return;
            if(!can0)req|=bit(b0+j);
            else if(can1)maybe|=bit(b0+j);
        }
        // Every zero-trace neighbor needs a witness against v in Q.
        // When q=2, all positives must see both vertices of Q if there is
        // a zero: Q is connected and meets the zero-trace part.
        int Q=((1<<q)-1)<<(m+1);
        if(i&&q&&count(pre.begin(),pre.end(),0)){req|=Q;maybe&=~Q;}
        for(int s=maybe;;s=(s-1)&maybe){
            int nb=req|s;
            if((i||(nb&Q)) && pc(nb)<=d){
                A h=add(g,nb);
                if(degree(h)<=d&&!bad(h,h.size()-1))complete(h,k+1);
            }
            if(!s||stopped||found)break;
        }
    }
    void choose(int lo){
        if((++nodes&1023)==0&&due()){stopped=true;return;}
        if(int(pre.size())==d){
            int z=count(pre.begin(),pre.end(),0);if(z==d)return;
            for(int i=0;i<d;i++){
                int k=pre[i];if(k&&1+pc(ms[k])+z+(z?2:0)>d)return;
                bool ok=false;
                for(int j=0;j<d;j++)if(i!=j&&bool(k)==bool(pre[j])&&rel[k][pre[j]].limit[0]<=d)ok=true;
                if(!ok)return;
            }
            for(auto [i,j]:weak){bool ok=false;for(int k:pre)
                if((ms[k]&bit(i))&&!(ms[k]&bit(j)))ok=true;if(!ok)return;}
            multis++;A g=add(a,0);
            if(q==2)g=add(add(g,0),bit(m+1));else if(q)abort();
            complete(g,0);return;
        }
        for(int k=lo;k<int(ms.size());k++){
            int s=ms[k];if((!q&&!s)||1+pc(s)>d)continue;
            bool ok=true;EACH(i,s)if(load[i]>=d)ok=false;
            for(int t:pre)if(min(rel[t][k].limit[0],rel[t][k].limit[1])>d ||
                (bool(k)!=bool(t)&&rel[t][k].limit[1]>d))ok=false;
            if(!ok)continue;
            EACH(i,s)load[i]++;pre.push_back(k);choose(k);pre.pop_back();EACH(i,s)load[i]--;
            if(stopped||found)return;
        }
    }
};
// Keep all distinguished inverse-fold presentations. No isomorphism
// assumption in the exclusion: only identical row vectors are merged.
set<A> grow(const set<A>& old,int cap){
    set<A> out;for(auto&a:old){
        if(degree(a)>cap)continue;
        int n=a.size(),avail=0;for(int i=0;i<n;i++)if(pc(a[i])<cap)avail|=bit(i);
        set<int> masks;for(int i=0;i<n;i++){
            int f=avail&(bit(i)|a[i]);for(int s=f;s;s=(s-1)&f)if(pc(s)<=cap)masks.insert(s);
        }
        for(int s:masks){A b=add(a,s);if(!bad(b,n))out.insert(move(b));}
    }return out;
}
int main(){
    cout.setf(ios::unitbuf);set<A> level;A a(14);
    while(cin>>a[0]){for(int i=1;i<14;i++)cin>>a[i];level.insert(a);}
    for(int m=14;m<=16;m++){
        if(m>14)level=grow(level,21-m);
        int id=0;cout<<"INVENTORY m="<<m<<" presentations="<<level.size()<<"\n";
        for(auto&b:level){
            if(!pfree(b)||!connected(b)||trap(b,m,2).empty())abort();
            Audit audit(b,id);
            if(found)return 0;
            if(stopped||due()){
                cout<<"PARTIAL m="<<m<<" first possibly incomplete id="<<id<<" total="<<level.size()<<"\n";
                return 0;
            }id++;
        }
        cout<<"DONE m="<<m<<" completed ids [0,"<<id<<")\n";
    }cout<<"END m14-kernel attachment branch\n";
}
'''
with TemporaryDirectory() as td:
    exe = str(Path(td)/"attach14")
    subprocess.run(["g++","-x","c++","-O3","-std=c++17","-o",exe,"-"],
                   input=src,text=True,check=True)
    p = subprocess.run([exe],input="\n".join(" ".join(map(str,a)) for a in seeds),
                       text=True,stdout=subprocess.PIPE,timeout=265,check=True)
ledger = defaultdict(list)
for line in p.stdout.splitlines():
    if line.startswith("L "):
        v = tuple(map(int,line.split()[1:]))
        ledger[v[:3]].append((line,v[3:]))
    elif line.startswith("TRAP "):
        masks = list(map(int,line.split()[1:]))
        print("closed trap: lexicographic i<=j<=l, uint32 LE, zlib/base85",
              base64.b85encode(zlib.compress(struct.pack(f"<{len(masks)}I",*masks),9)).decode())
    else:
        print(line)
for key, ls in sorted(ledger.items()):
    print("LEDGER m,d,q",key,"records",len(ls),"records with cap-access",sum(v[1]>0 for _,v in ls),
          "multisets,full_witnessed_graphs,parked_wins,unrestricted_checks",
          tuple(sum(v[i] for _,v in ls) for i in range(2,6)),
          "sha256",sha256(("\n".join(line for line,_ in ls)+"\n").encode()).hexdigest())
```
