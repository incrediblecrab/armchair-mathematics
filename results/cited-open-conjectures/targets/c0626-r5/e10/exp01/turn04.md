```python
from pathlib import Path
import subprocess

# Classify shortened codes under coordinate permutations only. Starting with
# [7,0], lengthening [7+d,d] by one systematic coordinate requires exactly
# 3^7 coset tests before symmetry reductions, not 3^(7d) matrix trials.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using K=array<uint16_t,14>;
const int Q=2187;
int pw[]={1,3,9,27,81,243,729,2187};
uint16_t addt[Q][Q],negv[Q];
uint8_t dg[Q][7],wt[Q],freqv[Q];
int d,n;
K orig;
uint64_t colorv[14];

uint64_t mix(uint64_t a) {
    a+=0x9e3779b97f4a7c15ULL;
    a=(a^(a>>30))*0xbf58476d1ce4e5b9ULL;
    a=(a^(a>>27))*0x94d049bb133111ebULL;
    return a^(a>>31);
}

struct Step { K res{},low{},fixed{}; int nf=0; };
K canonrec(int lev,const K &res,const K &low) {
    if(lev==d) { K k=low; sort(k.begin(),k.begin()+n); return k; }
    uint64_t top=0;
    for(int j=0;j<n;j++) if(res[j]) top=max(top,colorv[j]);
    Step branches[14];
    int nb=0,best=-1;
    K bestfixed{};
    for(int j=0;j<n;j++) {
        if(!res[j] || colorv[j]!=top || (j && orig[j]==orig[j-1])) continue;
        int t=0; while(!dg[res[j]][t]) ++t;
        Step s;
        for(int i=0;i<n;i++) {
            int f=dg[res[i]][t]*dg[res[j]][t]%3;
            int r=res[i], l=low[i];
            if(f) {
                r=addt[r][f==1?negv[res[j]]:res[j]];
                l=addt[l][f==1?negv[low[j]]:low[j]]+f*pw[lev];
            }
            s.res[i]=r; s.low[i]=l;
            if(!r) s.fixed[s.nf++]=l;
        }
        if(s.nf<best) continue;
        sort(s.fixed.begin(),s.fixed.begin()+s.nf);
        if(s.nf==best && bestfixed<s.fixed) continue;
        if(s.nf>best || s.fixed<bestfixed) {
            nb=0; best=s.nf; bestfixed=s.fixed;
        }
        branches[nb++]=s;
    }
    if(!nb) abort();
    K ans; ans.fill(65535);
    for(int h=0;h<nb;h++)
        ans=min(ans,canonrec(lev+1,branches[h].res,branches[h].low));
    return ans;
}

K canon(K k) {
    sort(k.begin(),k.begin()+n);
    orig=k;
    for(int i=0;i<n;i++) ++freqv[k[i]];
    // These rooted fingerprints only prioritize bases. Hash collisions
    // cause extra branches, never an identification of inequivalent codes.
    for(int i=0;i<n;i++) {
        int a=k[i];
        uint64_t v=0;
        for(int j=0;j<n;j++) {
            int b=k[j];
            uint64_t t=freqv[a]*16+freqv[negv[a]];
            for(int z:{b,negv[b],addt[a][b],addt[negv[a]][b],
                       addt[a][negv[b]],negv[addt[a][b]]})
                t=t*16+freqv[z];
            v+=mix(t);
        }
        colorv[i]=v;
    }
    for(int i=0;i<n;i++) --freqv[k[i]];
    return canonrec(0,k,K{});
}

string file(int h) { return "tern14_classes_"+to_string(h)+".bin"; }
int main(int argc,char **argv) {
    for(int a=0;a<Q;a++) {
        for(int j=0;j<7;j++) {
            int g=a/pw[j]%3;
            dg[a][j]=g; wt[a]+=g; negv[a]+=(3-g)%3*pw[j];
        }
        for(int b=0;b<Q;b++)
            addt[a][b]=3*addt[a/3][b/3]+(a%3+b%3)%3;
    }
    int start=atoi(argv[1]), stop=atoi(argv[2]);
    vector<K> cur;
    if(!start) cur.emplace_back();
    else {
        ifstream f(file(start),ios::binary);
        if(!f) return 2;
        K k; while(f.read((char*)&k,sizeof(k))) cur.push_back(k);
    }
    for(d=start+1;d<=stop;d++) {
        n=7+d;
        int h=d-1;
        set<K> nxt;
        long long tested=0,passed=0;
        for(size_t num=0;num<cur.size();num++) {
            const K &k=cur[num];
            int out[7],nr=0,mask=0;
            for(int i=0;i<n-1;i++) {
                int t=0; while(t<h && k[i]!=pw[t]) ++t;
                if(t<h && !(mask>>t&1)) mask|=1<<t;
                else out[nr++]=k[i];
            }
            if(nr!=7 || mask!=(1<<h)-1) abort();
            int rows[7]={};
            for(int j=0;j<7;j++) for(int t=0;t<h;t++)
                rows[t]+=pw[j]*dg[out[j]][t];
            vector<int> sums(pw[h]),order(pw[h]);
            for(int x=0;x<pw[h];x++) {
                order[x]=x;
                if(x) {
                    int t=0; while(!dg[x][t]) ++t;
                    sums[x]=addt[sums[x-pw[t]]][rows[t]];
                }
            }
            sort(order.begin(),order.end(),[](int a,int b){
                return max(wt[a],wt[negv[a]])>max(wt[b],wt[negv[b]]);
            });
            for(int v=0;v<Q;v++) {
                bool ok=true;
                for(int j=1;j<7;j++)
                    if(out[j]==out[j-1] && dg[v][j]<dg[v][j-1]) {ok=false;break;}
                if(!ok) continue;
                tested++;
                for(int x:order) {
                    int z=addt[sums[x]][v];
                    int w=1+wt[x]+wt[z], u=2+wt[negv[x]]+wt[negv[z]];
                    if(w==14 || w==15 || u==14 || u==15) {ok=false;break;}
                }
                if(!ok) continue;
                ++passed;
                K child{};
                for(int t=0;t<d;t++) child[t]=pw[t];
                for(int j=0;j<7;j++) child[d+j]=out[j]+pw[h]*dg[v][j];
                if(d==7) {
                    cout<<"SURVIVOR systematic generator [I|B], B rows:\n";
                    for(int t=0;t<7;t++) {
                        for(int j=0;j<7;j++) cout<<int(dg[child[d+j]][t]);
                        cout<<"\n";
                    }
                    cout.flush(); return 0;
                }
                nxt.insert(canon(child));
            }
            if((num+1)%2000==0)
                cout<<"d "<<d<<" parents "<<num+1<<"/"<<cur.size()
                    <<" classes so far "<<nxt.size()<<endl;
        }
        cout<<"[n,d]=["<<n<<","<<d<<"] parents "<<cur.size()
            <<" tested extensions "<<tested<<" passed "<<passed
            <<" exact coordinate-permutation classes "<<nxt.size()<<endl;
        ofstream f(file(d),ios::binary);
        for(const auto &k:nxt) f.write((const char*)&k,sizeof(k));
        if(!f) return 3;
        cur.assign(nxt.begin(),nxt.end());
        if(cur.empty()) break;
    }
}
'''
Path('tern14_extend.cpp').write_text(src)
subprocess.run(['g++','-O3','-std=c++17','tern14_extend.cpp','-o','tern14_extend'],
               check=True)
try:
    p = subprocess.run(['./tern14_extend','0','7'],timeout=265,stdout=subprocess.PIPE,
                       text=True,check=True)
    print(p.stdout,flush=True)
    if 'SURVIVOR' in p.stdout:
        import numpy as np
        B=np.array([list(map(int,s)) for s in p.stdout.splitlines()[-7:]],dtype=int)
        # Reorder code coordinates to (B^T y,y); then M=-B^T.
        M=-B.T%3
        H=np.column_stack((np.eye(7,dtype=int),M))
        print('H columns:',H.T.tolist())
        F=np.zeros((16,)+(3,)*7,dtype=np.int64)
        F[(0,)*8]=1
        for g in [*np.repeat(H.T,2,axis=0),np.zeros(7,dtype=int)]:
            F[1:]+=np.roll(F[:-1],tuple(map(int,g)),axis=tuple(range(1,8)))
        print('indexed F(15,0):',int(F[(15,)+(0,)*7]))
        assert F[(15,)+(0,)*7]==0
except subprocess.TimeoutExpired as e:
    print((e.stdout or b'').decode(),flush=True)
    print('Time slice ended. Fully completed levels:',
          sorted(p.name for p in Path('.').glob('tern14_classes_*.bin')))
```
