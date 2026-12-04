```python
import os
import shutil
import subprocess
import tempfile

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using M=uint32_t;
using I=int64_t;
constexpr M U=(1u<<31)-1;
int pc(M x){return __builtin_popcount(x);}
int idx(M x){return __builtin_ctz(x);}
M rot(M x,int k){k=(k+31)%31;return ((x<<k)&U)|(x>>(31-k));}
bool first(M x){
    for(M y=x&(x-1);y;y&=y-1)if(rot(x,-idx(y))<x)return false;
    return true;
}
M lut[31][4][256];
M img(M x,int a){
    auto &v=lut[a];return v[0][x&255]|v[1][x>>8&255]|v[2][x>>16&255]|v[3][x>>24];
}
struct Tr{int a,b;M t;};
vector<Tr> tr;
I C[32][32];
vector<M> halves[2][17][31];
void init(){
    C[0][0]=1;
    for(int i=1;i<=31;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];}
    for(int a=1;a<31;a++)for(int j=0;j<4;j++)for(M v=1;v<256;v++)
        lut[a][j][v]=lut[a][j][v&(v-1)]|1u<<(a*(8*j+idx(v))%31);
    for(int a=1;a<31;a++)for(int b=a+1;b<31;b++){
        M t=1u|1u<<a|1u<<b;if(first(t))tr.push_back({a,b,t});
    }
    assert(tr.size()==145);
    for(int j=0;j<2;j++)for(M v=0;v<(1u<<(15+j));v++){
        M x=v<<(15*j);int s=0;for(M y=x;y;y&=y-1)s+=idx(y);
        halves[j][pc(x)][s%31].push_back(x);
    }
}
vector<M> reps(int d){
    vector<M> v;I centered=0;
    for(int k=max(d-16,0);k<=min(d,15);k++)for(int s=0;s<31;s++)
        for(M l:halves[0][k][s])for(M h:halves[1][d-k][(31-s)%31]){
            M x=l|h;centered++;bool ok=true;
            for(int a=2;a<31 && ok;a++)ok=img(x,a)>=x;
            if(ok)v.push_back(x);
        }
    assert(centered*31==C[31][d]);I burn=centered;
    for(int a=2;a<31;a++){
        int o=1;for(int t=a;t!=1;t=t*a%31)o++;
        for(int e=0;e<2;e++)if((d-e)%o==0)burn+=C[30/o][(d-e)/o];
    }
    assert(30*(I)v.size()==burn);
    sort(v.begin(),v.end());return v;
}
struct Flat{
    vector<M> key,wt,slot;
    Flat():slot(64){}
    static M hash(M x){x^=x>>16;x*=0x7feb352du;x^=x>>15;x*=0x846ca68bu;return x^(x>>16);}
    unsigned at(M k)const{
        unsigned h=hash(k)&(slot.size()-1);
        while(slot[h]&&key[slot[h]-1]!=k)h=(h+1)&(slot.size()-1);
        return h;
    }
    void add(M k,M w){
        unsigned h=at(k);
        if(slot[h]){wt[slot[h]-1]+=w;return;}
        key.push_back(k);wt.push_back(w);slot[h]=key.size();
        if(10*key.size()>7*slot.size()){
            slot.assign(2*slot.size(),0);
            for(unsigned i=0;i<key.size();i++)slot[at(key[i])]=i+1;
        }
    }
    M get(M k)const{auto s=slot[at(k)];return s?wt[s-1]:0;}
};
Flat local(M D,const M* pt){
    Flat f;f.add(U,1);vector<M> old;
    for(M h=D;h;h&=h-1){
        M p=pt[idx(h)];old=f.wt;
        for(unsigned i=0;i<old.size();i++){
            M x=f.key[i],y=x&p;
            if(y==x)f.wt[i]+=old[i];else if(pc(y)>=3)f.add(y,old[i]);
        }
    }
    return f;
}
// For an orbit of a witness mask m, two rotations with offsets i,j
// intersect exactly when j-i belongs to m-m. Compute that graph's
// clique number; the color classes below are independent sets.
struct Clique{
    M adj[31];int best;
    void rec(M p,int depth){
        best=max(best,depth);
        if(depth+pc(p)<=best)return;
        int order[31],color[31],n=0,c=0;
        for(M rem=p;rem;){
            ++c;
            for(M avail=rem;avail;){
                M b=avail&-avail;int j=idx(b);
                order[n]=j;color[n++]=c;
                rem^=b;avail=(avail^b)&~adj[j];
            }
        }
        while(n){
            --n;if(depth+color[n]<=best)return;
            int j=order[n];rec(p&adj[j],depth+1);p^=1u<<j;
        }
    }
    int solve(M diff,M allowed,int lb){
        if(diff==U)return pc(allowed);
        best=lb;
        for(int i=0;i<31;i++)adj[i]=rot(diff^1u,i);
        if(allowed==U)rec(diff^1u,1);else rec(allowed,0);
        return best;
    }
};
int omega[32768];
struct Orbit{M neg,diff;int w,k,alpha;};
vector<Orbit> orbits(const Flat& f,I A){
    vector<Orbit> o;I check=1;
    for(unsigned i=0;i<f.key.size();i++){
        M m=f.key[i];if(m==U || !first(m))continue;
        int k=pc(m),w=f.wt[i];check+=(I)w*k;
        M diff=0;for(M x=m;x;x&=x-1)diff|=rot(m,-idx(x));
        int &val=omega[(diff>>1)&32767];
        if(!val){Clique q;val=q.solve(diff,U,k);}
        assert(val>=k);o.push_back({img(m,30),diff,w,k,val});
    }
    assert(check==A);
    sort(o.begin(),o.end(),[](auto p,auto q){return p.w>q.w;});return o;
}
void verify_double(M D,Tr tr,I expected){
    M R[31];for(int i=0;i<31;i++)R[i]=rot(D,i);
    I count=0;M prior=0;
    for(int t:{0,tr.a,tr.b}){
        M r=R[t],h=r;
        for(;;){
            bool seen=false;
            for(M v=prior;v&&!seen;v&=v-1)seen=!(h&~R[idx(v)]);
            if(!seen){
                M m=0;for(int i=0;i<31;i++)if(!(h&~R[i]))m|=1u<<i;
                if(pc(m)>=3 && pc(m&tr.t)>=2)count++;
            }
            if(!h)break;h=(h-1)&r;
        }
        prior|=1u<<t;
    }
    // Any two selected masks share an anchor bit.
    assert(count==expected && count>(1ll<<pc(D)));
    printf("VERIFIED EXCESS D=%u T=%u count=%lld masks={realized m: |m|>=3, |m&T|>=2}\n",
           D,tr.t,(long long)count);exit(0);
}
struct Stats{
    I closed=0,above=0,orbitBound=0,inducedBound=0,exact=0,remain=0;
    I peakRaw=0,peakLower=0,peakUpper=0;
    M worstD=0,worstT=0;
    void print(int d,int done,int all){
        printf("d=%d D=%d/%d closed=%lld raw_over=%lld orbit_pruned=%lld further_induced_pruned=%lld exact_by_lower_equals_upper=%lld unresolved_threshold=%lld peak_raw_over=%lld peak_feasible=%lld peak_upper_on_raw_survivors=%lld worstD=%u worstT=%u\n",
            d,done,all,(long long)closed,(long long)above,(long long)orbitBound,
            (long long)inducedBound,(long long)exact,(long long)remain,(long long)peakRaw,
            (long long)peakLower,(long long)peakUpper,worstD,worstT);
    }
};
void examine(M D,int d,Stats& st){
    I cap=1ll<<d;M R[31],pt[31];int hp[32]={},hc[32]={},pl[16]={};
    for(int i=0;i<31;i++){
        R[i]=rot(D,i);pt[i]=rot(img(D,30),i);if(i)hp[pc(D&R[i])]++;
    }
    array<int,145> c;array<bool,145> ok;
    for(int j=0;j<145;j++){
        auto [a,b,T]=tr[j];M h=D&R[a]&R[b],m=U;c[j]=pc(h);hc[c[j]]++;
        for(M y=h;y;y&=y-1)m&=pt[idx(y)];
        ok[j]=(m==T);st.closed+=ok[j];
        for(int z:{a,b,b-a}){int f=min(z,31-z);pl[f]=max(pl[f],c[j]);}
    }
    I au=0;
    for(int j=0;j<=d;j++){
        I p=0,t=0;for(int i=j;i<=d;i++){p+=hp[i]*C[i][j];t+=hc[i]*C[i][j];}
        au+=min(C[d][j],min(p/2,3*t));
    }
    vector<int> candidates;
    for(int j=0;j<145;j++)if(ok[j]){
        auto [a,b,T]=tr[j];I ub=3*au+(1ll<<c[j]);
        for(int z:{a,b,b-a})ub-=1ll<<pl[min(z,31-z)];
        if(ub>cap)candidates.push_back(j);
    }
    if(candidates.empty())return;
    Flat f=local(D,pt);I A=0,P[31]={};
    for(unsigned i=0;i<f.key.size();i++){
        M w=f.wt[i];A+=w;for(M x=f.key[i];x;x&=x-1)P[idx(x)]+=w;
    }
    vector<Orbit> o;
    for(int j:candidates){
        auto [a,b,T]=tr[j];I triple=1ll<<c[j],pairSum=P[a]+P[b]+P[b-a];
        I raw=3*A-pairSum+triple;
        if(raw<=cap)continue;
        st.above++;st.peakRaw=max(st.peakRaw,raw);assert(f.get(T));
        I doubles=pairSum-2*triple,lb=max(A,doubles);
        if(doubles>cap)verify_double(D,tr[j],doubles);
        st.peakLower=max(st.peakLower,lb);
        if(o.empty())o=orbits(f,A);
        I ub=1,check=1;
        for(auto z:o){
            M p=z.neg|rot(z.neg,a)|rot(z.neg,b);
            int k=pc(p);ub+=(I)min(k,z.alpha)*z.w;check+=(I)k*z.w;
        }
        assert(check==raw && ub>=lb);
        if(ub<=cap)st.orbitBound++;
        else{
            // Tighten by solving each induced orbit, in descending weight.
            // Every anchor star provides k mutually compatible allowed rotations.
            for(auto z:o){
                M p=z.neg|rot(z.neg,a)|rot(z.neg,b);
                int old=min(pc(p),z.alpha);
                if(old==z.k || z.diff==U || p==U)continue;
                Clique q;int exact=q.solve(z.diff,p,z.k);
                assert(exact<=old);
                ub-=(I)(old-exact)*z.w;
                if(ub<=cap)break;
            }
            if(ub<=cap)st.inducedBound++;else st.remain++;
        }
        assert(ub>=lb);
        if(ub==lb)st.exact++;
        if(ub>st.peakUpper){st.peakUpper=ub;st.worstD=D;st.worstT=T;}
    }
}
int main(){
    setbuf(stdout,nullptr);init();
    auto start=chrono::steady_clock::now();
    for(int d:{24,25,26,27}){
        auto ds=reps(d);Stats s;int done=0;
        for(M D:ds){
            examine(D,d,s);done++;
            if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>255){
                puts("PARTIAL");s.print(d,done,ds.size());return 0;
            }
        }
        s.print(d,done,ds.size());
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    exe = os.path.join(td, "orbit_bound")
    subprocess.run([shutil.which("c++"), "-O3", "-march=native", "-std=c++17",
                    "-x", "c++", "-", "-o", exe], input=src, text=True, check=True)
    subprocess.run([exe], check=True)
```
