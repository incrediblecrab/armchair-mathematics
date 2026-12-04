```python
from pathlib import Path
import subprocess
import numpy as np

work = Path("tern14_extension_v2")
work.mkdir(exist_ok=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using K = array<uint16_t,14>;
const int Q=2187, pw[]={1,3,9,27,81,243,729,2187};
uint16_t plusv[Q][Q], negv[Q];
uint8_t dig[Q][7], wt[Q], freqv[Q];
int d,n;
K orig;
uint64_t colorv[14];

uint64_t mix(uint64_t a) {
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
        int t=0;
        while(!dig[res[j]][t]) ++t;
        Step s;
        for(int i=0;i<n;i++) {
            int f=dig[res[i]][t]*dig[res[j]][t]%3;
            int r=res[i],l=low[i];
            if(f) {
                r=plusv[r][f==1?negv[res[j]]:res[j]];
                l=plusv[l][f==1?negv[low[j]]:low[j]]+f*pw[lev];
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
    for(int j=0;j<nb;j++)
        ans=min(ans,canonrec(lev+1,branches[j].res,branches[j].low));
    return ans;
}
K canon(K k) {
    sort(k.begin(),k.begin()+n);
    orig=k;
    for(int i=0;i<n;i++) ++freqv[k[i]];
    for(int i=0;i<n;i++) {
        if(i && k[i]==k[i-1]) {colorv[i]=colorv[i-1];continue;}
        int a=k[i];
        uint64_t sum=0;
        for(int j=0;j<n;j++) {
            int b=k[j];
            uint64_t h=freqv[a]*16+freqv[negv[a]];
            for(int z:array<int,6>{b,negv[b],plusv[a][b],plusv[negv[a]][b],
                                  plusv[a][negv[b]],negv[plusv[a][b]]})
                h=16*h+freqv[z];
            sum+=mix(h+0x9e3779b97f4a7c15ULL);
        }
        colorv[i]=sum;
    }
    for(int i=0;i<n;i++) --freqv[k[i]];
    return canonrec(0,k,K{});
}
int main() {
    for(int a=0;a<Q;a++) {
        for(int i=0;i<7;i++) {
            int g=a/pw[i]%3;
            dig[a][i]=g; wt[a]+=g; negv[a]+=(3-g)%3*pw[i];
        }
        for(int b=0;b<Q;b++)
            plusv[a][b]=3*plusv[a/3][b/3]+(a%3+b%3)%3;
    }
    vector<K> cur(1,K{});
    for(d=1;d<=7;d++) {
        n=7+d;
        int h=d-1;
        string stem="level_"+to_string(d), complete=stem+".bin";
        ifstream fin(complete,ios::binary);
        if(fin) {
            cur.clear();
            K k;
            while(fin.read((char*)&k,sizeof(k))) cur.push_back(k);
            cout<<"resumed completed ["<<n<<","<<d<<"]: "<<cur.size()<<" classes"<<endl;
            if(cur.empty()) break;
            continue;
        }
        set<K> nxt;
        uint64_t tested=0,passed=0;
        vector<int> order(pw[h]);
        iota(order.begin(),order.end(),0);
        sort(order.begin(),order.end(),[](int a,int b){
            return max(wt[a],wt[negv[a]])>max(wt[b],wt[negv[b]]);
        });
        for(size_t beg=0;beg<cur.size();beg+=128) {
            const size_t end=min(beg+128,cur.size());
            string part=stem+"_part_"+to_string(beg)+".bin";
            ifstream old(part,ios::binary);
            if(old) {
                uint64_t counts[2]; old.read((char*)counts,sizeof(counts));
                if(!old) abort();
                tested+=counts[0]; passed+=counts[1];
                K k; while(old.read((char*)&k,sizeof(k))) nxt.insert(k);
                continue;
            }
            vector<K> fresh;
            uint64_t counts[2]={};
            for(size_t num=beg;num<end;num++) {
                const K &k=cur[num];
                int out[7],nr=0,mask=0;
                for(int i=0;i<n-1;i++) {
                    int t=0; while(t<h && k[i]!=pw[t]) ++t;
                    if(t<h && !(mask>>t&1)) mask|=1<<t;
                    else { if(nr==7) abort(); out[nr++]=k[i]; }
                }
                if(nr!=7 || mask!=(1<<h)-1) abort();
                int rows[7]={};
                for(int j=0;j<7;j++) for(int t=0;t<h;t++)
                    rows[t]+=pw[j]*dig[out[j]][t];
                int sums[2187]={};
                for(int x=1;x<pw[h];x++) {
                    int t=0; while(!dig[x][t]) ++t;
                    sums[x]=plusv[sums[x-pw[t]]][rows[t]];
                }
                for(int v=0;v<Q;v++) {
                    bool ok=true;
                    for(int j=1;j<7;j++)
                        if(out[j]==out[j-1] && dig[v][j]<dig[v][j-1]) {ok=false;break;}
                    if(!ok) continue;
                    ++counts[0];
                    for(int x:order) {
                        int z=plusv[sums[x]][v];
                        int w=1+wt[x]+wt[z], u=2+wt[negv[x]]+wt[negv[z]];
                        if(w==14 || w==15 || u==14 || u==15) {ok=false;break;}
                    }
                    if(!ok) continue;
                    ++counts[1];
                    K child{};
                    for(int t=0;t<d;t++) child[t]=pw[t];
                    for(int j=0;j<7;j++) child[d+j]=out[j]+pw[h]*dig[v][j];
                    if(d==7) {
                        cout<<"SURVIVOR"<<endl;
                        for(int t=0;t<7;t++) {
                            for(int j=0;j<7;j++) cout<<int(dig[child[d+j]][t]);
                            cout<<endl;
                        }
                        return 0;
                    }
                    K c=canon(child);
                    if(nxt.insert(c).second) fresh.push_back(c);
                }
            }
            string tmp=part+".tmp";
            ofstream f(tmp,ios::binary);
            f.write((char*)counts,sizeof(counts));
            for(const K &k:fresh) f.write((const char*)&k,sizeof(k));
            f.close();
            if(!f || rename(tmp.c_str(),part.c_str())) return 2;
            tested+=counts[0]; passed+=counts[1];
            if(end%2048==0)
                cout<<"level "<<d<<" parents "<<end<<"/"<<cur.size()
                    <<" classes "<<nxt.size()<<endl;
        }
        cout<<"["<<n<<","<<d<<"] parents "<<cur.size()<<" tested "<<tested
            <<" passed "<<passed<<" permutation classes "<<nxt.size()<<endl;
        string tmp=complete+".tmp";
        ofstream f(tmp,ios::binary);
        for(const K &k:nxt) f.write((const char*)&k,sizeof(k));
        f.close();
        if(!f || rename(tmp.c_str(),complete.c_str())) return 2;
        cur.assign(nxt.begin(),nxt.end());
        if(cur.empty()) break;
    }
}
'''
(work/"extend.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17","extend.cpp","-o","extend"], cwd=work, check=True)
try:
    p = subprocess.run(["./extend"], cwd=work, capture_output=True, timeout=260, check=True)
    text = p.stdout.decode()
except subprocess.TimeoutExpired as e:
    text = (e.stdout or b"").decode()
    print("Time slice ended; completed 128-parent chunks are checkpointed.")
print(text, flush=True)
if "SURVIVOR\n" in text:
    B = np.array([list(map(int,s)) for s in text.split("SURVIVOR\n")[1].splitlines()[:7]])
    M = -B.T % 3
    H = np.column_stack((np.eye(7,dtype=int), M))
    Y = np.indices((3,)*7,dtype=np.int16).reshape(7,-1).T
    W = Y.sum(1) + (Y@B % 3).sum(1)
    print("M columns:", M.T.tolist(), "digit-sum histogram:", np.bincount(W,minlength=29).tolist())
    F = np.zeros((16,)+(3,)*7,dtype=np.int64)
    F[(0,)*8] = 1
    for g in [*np.repeat(H.T,2,axis=0), np.zeros(7,dtype=int)]:
        F[1:] += np.roll(F[:-1],tuple(map(int,g)),axis=tuple(range(1,8)))
    print("Full indexed F(15,0):",int(F[(15,)+(0,)*7]))
    assert not np.any((W==14)|(W==15)) and F[(15,)+(0,)*7]==0
```
