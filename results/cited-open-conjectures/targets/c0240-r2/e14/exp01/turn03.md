```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import hashlib, shutil, subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <map>
#include <numeric>
using namespace std;
using U=uint64_t;
const U F=(U(1)<<35)-1;
int pc(U x){return __builtin_popcountll(x);}
int lo(U x){return __builtin_ctzll(x);}
U bit(int i){return U(1)<<i;}
U rot(U x,int i){return ((x<<i)&F)|(x>>(35-i));}

int P[42][128],typeid_[128],weight_[128],nt,ty[5],ord[5],val[5],target;
U bits[5][128];
vector<int> orb[128],base[128];
vector<pair<int,int>> choices[256][128],tri;
vector<array<int,5>> rows,stab;
struct Rec{U B,n1,n2;int R;};
vector<Rec> keep[36];
int totals[36];

void init(){
    int g=0;
    for(int a=1;a<7;a++)for(int h=0;h<7;h++,g++)
        for(int x=0;x<128;x++)for(int k=0;k<7;k++)
            if((x>>k)&1)P[g][x]|=1<<((a*k+h)%7);
    fill(typeid_,typeid_+128,-1);
    for(int x=0;x<128;x++)if(typeid_[x]<0){
        for(g=0;g<42;g++)typeid_[P[g][x]]=nt;
        weight_[nt++]=pc(x);
    }
    for(int x=0;x<128;x++)orb[typeid_[x]].push_back(x);
    for(int x=0;x<128;x++)for(g=0;g<42;g++)
        if(P[g][x]==orb[typeid_[x]][0])base[x].push_back(g);
    U all=bit(42)-1;
    vector<U> sub{all};
    map<U,int> id{{all,0}};
    for(size_t h=0;h<sub.size();h++)
        for(int t=0;t<nt;t++)for(int x:orb[t]){
            U st=0;bool least=true;
            for(U q=sub[h];q;q&=q-1){
                int j=lo(q);
                if(P[j][x]<x){least=false;break;}
                if(P[j][x]==x)st|=bit(j);
            }
            if(!least)continue;
            if(!id.count(st)){assert(sub.size()<256);id[st]=int(sub.size());sub.push_back(st);}
            choices[h][t].push_back({x,id.at(st)});
        }
    for(int a=1;a<5;a++)for(int h=0;h<5;h++){
        array<int,5> s;
        for(int j=0;j<5;j++)s[j]=(a*j+h)%5;
        rows.push_back(s);
    }
    for(int j=0;j<5;j++)for(int x=0;x<128;x++)for(int i=j;i<35;i+=5)
        if((x>>(i%7))&1)bits[j][x]|=bit(i);
    for(int u=1;u<35;u++)for(int v=u+1;v<35;v++){
        pair<int,int> p{u,v};
        if(p<=make_pair(v-u,35-u)&&p<=make_pair(35-v,35+u-v))tri.push_back(p);
    }
    assert(tri.size()==187);
}
void eval(U B,int b,int m,U y){
    totals[b]++;
    int c=35-b;U S=bit(c),n1=y<<(c-m);
    if(3*n1<=2*S)return;
    U C=F^B,I[35],n2=0;
    for(int t=1;t<35;t++)I[t]=C&rot(C,t);
    for(auto [u,v]:tri)n2+=bit(pc(I[u]&I[v]));
    n2*=3;
    if(3*n2<=S)return;
    int R=0;
    for(int r=3;r<=c;r++){
        if(r*n1<(S+1)*(r-1)||r*n2<(S+1)*((r-1)*(r-2)/2))break;
        R=r;
    }
    if(R)keep[b].push_back({B,n1,n2,R});
}
void assign_(int h,int gr,U x){
    if(h<5){
        int j=ord[h];
        for(auto [v,k]:choices[gr][ty[j]]){
            val[j]=v;assign_(h+1,k,x|bits[j][v]);
        }
        return;
    }
    int p=ord[0];
    for(auto &s:stab)for(int g:base[val[s[p]]])
        for(int k=1;k<5;k++){
            int i=ord[k],z=P[g][val[s[i]]];
            if(z<val[i])return;
            if(z>val[i])break;
        }
    U y=0;
    for(int t=1;t<=17;t++)y+=bit(pc(x&rot(x,t)));
    y*=2;eval(x,target,target,y);
    if(35-target<=25)eval(F^x,35-target,target,y);
}
void patterns(int d,int left){
    if(d<5){
        for(int t=0;t<nt;t++)if(weight_[t]<=left&&left-weight_[t]<=7*(4-d)){
            ty[d]=t;patterns(d+1,left-weight_[t]);
        }
        return;
    }
    if(left)return;
    stab.clear();
    for(size_t k=1;k<rows.size();k++){
        auto &s=rows[k];int i=0;
        while(i<5&&ty[s[i]]==ty[i])i++;
        if(i==5)stab.push_back(s);else if(ty[s[i]]<ty[i])return;
    }
    iota(ord,ord+5,0);
    stable_sort(ord,ord+5,[](int a,int b){return orb[ty[a]].size()>orb[ty[b]].size();});
    assign_(0,0,0);
}

U hash_(U x){x^=x>>23;x*=0x2127599bf4325c37ULL;return x^(x>>47);}
struct DP{
    vector<U> keys;
    vector<int> w,old,slot;
    DP():slot(1024,-1){}
    int get(U x){
        if(keys.size()*2>=slot.size()){
            slot.assign(slot.size()*2,-1);
            for(int i=0;i<(int)keys.size();i++){
                size_t s=hash_(keys[i])&(slot.size()-1);
                while(slot[s]>=0)s=(s+1)&(slot.size()-1);
                slot[s]=i;
            }
        }
        size_t s=hash_(x)&(slot.size()-1);
        while(slot[s]>=0){
            if(keys[slot[s]]==x)return slot[s];
            s=(s+1)&(slot.size()-1);
        }
        int i=keys.size();slot[s]=i;keys.push_back(x);w.push_back(0);return i;
    }
    void add(U M){
        old=w;
        for(int i=0;i<(int)old.size();i++){
            U z=keys[i]&M;
            int k=(z==keys[i]?i:get(z));
            w[k]+=old[i];
        }
    }
};

U shiftp(U x,int s,int p){
    return ((x<<s)&(bit(p)-1))|(x>>(p-s));
}
bool canonical(U A,int p){
    for(U q=A&(A-1);q;q&=q-1)
        if(shiftp(A,p-lo(q),p)<A)return false;
    return true;
}
U tree(U A,U *pair,int p){
    int v[35],n=0;
    for(U q=A;q;q&=q-1)v[n++]=lo(q);
    U best[35]={},s=0;bool used[35]={};
    for(int k=0;k<n;k++){
        int i=-1;
        for(int j=0;j<n;j++)if(!used[j]&&(i<0||best[j]>best[i]))i=j;
        s+=best[i];used[i]=true;
        for(int j=0;j<n;j++)if(!used[j])best[j]=max(best[j],pair[(p+v[j]-v[i])%p]);
    }
    return s;
}

int main(){
    init();
    for(target=8;target<=17;target++)patterns(0,target);
    int expected[]={28260,84400,219207,497574,994796,1759248,2764181,3869216,4836286,5405026,
                    5405026,4836286,3869216,2764181,1759248,994796,497574,219207};
    int pass[]={1651,559,312,295,244,267,277,272,278,276,276,278,272,277,267,244,295,312};
    for(int b=8;b<=25;b++)assert(totals[b]==expected[b-8]&&(int)keep[b].size()==pass[b-8]);
    puts("Regenerated all 6652 survivors; b input rD-pass tree-pass exact-neighborhood-pass feasible-(B,r) max-local-masks");
    fflush(stdout);
    for(int b=25;b>=8;b--){
        int dc=0,tc=0,ec=0,nbr=0,mx=0;
        for(auto [B,n1,n2,R]:keep[b]){
            U C=F^B,S=bit(35-b);
            int p=1;while(rot(C,p)!=C)p++;
            U pts[35]={};
            for(int t=0;t<p;t++)for(U q=rot(C,t);q;q&=q-1)pts[lo(q)]|=bit(t);
            DP d;d.get(bit(p)-1);d.w[0]=1;
            for(U q=C;q;q&=q-1)d.add(pts[lo(q)]);
            mx=max(mx,(int)d.keys.size());
            U pair[37][35]={},s0=0,s1=0,s2=0;
            vector<pair<U,int>> byh[36];
            for(int i=0;i<(int)d.keys.size();i++){
                U M=d.keys[i],v=d.w[i];int h=pc(M);
                assert(M&1);
                s0+=v;
                int a=h*(35/p)-1;
                s1+=v*a;s2+=v*(a*(a-1)/2);
                for(U q=M;q;q&=q-1)pair[h][lo(q)]+=v;
                byh[h].push_back({M,(int)v});
            }
            assert(s0==S&&s1==n1&&s2==n2);
            for(int r=p-1;r>=1;r--)for(int t=0;t<p;t++)pair[r][t]+=pair[r+1][t];
            bool D=false,T=false;U ers=0;
            for(int r=3;r<=min(R,p);r++){
                if(byh[r].empty()||r*pair[r][0]<=S)continue;
                D=true;
                for(auto [A,ignore]:byh[r]){
                    if(!canonical(A,p)||r*pair[r][0]-tree(A,pair[r],p)<=S)continue;
                    T=true;
                    U mass=0,earlier=0;
                    for(U q=A;q;q&=q-1){
                        int t=lo(q);
                        U forbidden=shiftp(earlier,p-t,p);
                        if(!forbidden)mass+=pair[r][0];
                        else for(int h=r;h<=p;h++)for(auto [M,w]:byh[h])
                            if(!(M&forbidden))mass+=w;
                        earlier|=bit(t);
                        if(mass>S)break;
                    }
                    if(mass>S){ers|=bit(r);break;}
                }
            }
            dc+=D;tc+=T;ec+=bool(ers);nbr+=pc(ers);
            if(ers)printf("KEEP %d %llu %llu\n",b,(unsigned long long)B,(unsigned long long)ers);
        }
        printf("ROW %d %zu %d %d %d %d %d\n",b,keep[b].size(),dc,tc,ec,nbr,mx);
        fflush(stdout);
    }
}
'''
with TemporaryDirectory(dir=".") as tmp:
    exe = Path(tmp).resolve()/"screen"
    cc = next(shutil.which(x) for x in ("c++","g++","clang++") if shutil.which(x))
    subprocess.run([cc,"-std=c++17","-O3","-march=native","-x","c++","-","-o",str(exe)],
                   input=src,text=True,check=True)
    p=subprocess.Popen([str(exe)],stdout=subprocess.PIPE,text=True)
    counts=Counter()
    kept=[]
    for line in p.stdout:
        if line.startswith("KEEP "):
            _,b,B,ers=line.split()
            kept.append((int(B),int(ers)))
            counts[int(b)]+=1
        else:
            print(line.rstrip(),flush=True)
    assert p.wait()==0
    import base64, zlib
    from struct import pack
    blob=b''.join(pack("<QI",B,ers) for B,ers in kept)
    print("Exact-neighborhood survivors:",len(kept),"sha256:",hashlib.sha256(blob).hexdigest())
    enc=base64.b85encode(zlib.compress(blob,9)).decode()
    if len(enc)<=20000:
        print("PACKED",enc)
    else:
        print("First 20 (B, feasible-r bitset):",kept[:20])
```
