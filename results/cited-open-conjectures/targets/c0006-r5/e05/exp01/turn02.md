```python
import os
import shutil
import subprocess
import tempfile
from collections import Counter
from itertools import combinations
from pathlib import Path

source = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
using Clock = chrono::steady_clock;
using Word = vector<int>;
mt19937_64 gen(413014);
bool blue[8][8];
int ri(int n) { return gen()%n; }
double uniform01() { return (gen() >> 11)*0x1.0p-53; }

double energy(const Word &w, double B) {
    // At a blue pair, L=B^2+B*sum(inner R); R is the row analogue.
    double col[64]={}, total=0;
    for(int i=int(w.size())-2;i>=0;--i) {
        double row=0;
        const bool *allowed=blue[w[i]];
        for(int j=i+1;j<int(w.size());++j) if(allowed[w[j]]) {
            double l=B*B+B*col[j], r=B*B+B*row;
            col[j]+=r; row+=l;
        }
        total+=row;
    }
    return log(total)/log(B);
}

pair<int,uint64_t> exact(const Word &w) {
    int col[64]={}, best=1;
    uint64_t ways[64]={}, num=0;
    auto update=[](int d,uint64_t c,int &v,uint64_t &n) {
        if(d>v) {v=d;n=c;} else if(d==v) n+=c;
    };
    for(int i=int(w.size())-2;i>=0;--i) {
        int row=0;uint64_t rw=0;
        for(int j=i+1;j<int(w.size());++j) if(blue[w[i]][w[j]]) {
            int l=max(2,col[j]+1),r=max(2,row+1);
            uint64_t nl=col[j]?ways[j]:1,nr=row?rw:1;
            update(l,nl,best,num);
            update(l,nl,row,rw); update(r,nr,col[j],ways[j]);
        }
    }
    return {best,num};
}

void mutate(Word &w) {
    int n=w.size(),a=ri(n),b=ri(n),mode=ri(100);
    if(a>b) swap(a,b);
    if(a==b) return;
    if(mode<23) swap(w[a],w[b]);
    else if(mode<46) {
        if(ri(2)) rotate(w.begin()+a,w.begin()+a+1,w.begin()+b+1);
        else rotate(w.begin()+a,w.begin()+b,w.begin()+b+1);
    }
    else if(mode<59) reverse(w.begin()+a,w.begin()+b+1);
    else if(mode<78) {
        int k=a+1+ri(b-a);
        rotate(w.begin()+a,w.begin()+k,w.begin()+b+1);
    } else if(mode<91) {
        int x=w[a],y=w[b];
        for(int i=a;i<=b;++i) {
            if(w[i]==x) {
                for(int j=i+1;j<=b;++j) if(w[j]==y) {
                    swap(w[i],w[j]);i=j;break;
                }
            }
        }
    } else {
        int t=1+ri(min(6,b-a));
        for(int k=0;k<t;++k) swap(w[a+ri(b-a+1)],w[a+ri(b-a+1)]);
    }
}
string text(const Word &w) {
    string s;for(int a:w)s+=char('0'+a);return s;
}
Word lift(Word w) {
    for(int a:{1,2,4,5,7}) {
        vector<int> p;
        for(int i=0;i<int(w.size());++i) if(w[i]==a) p.push_back(i);
        w.insert(w.begin()+p[ri(p.size())],a);
    }
    return w;
}
int main() {
    for(int a=0;a<8;++a)for(int b=0;b<8;++b) {
        int d=(a-b+8)%8;blue[a][b]=d<3||d>5;
    }
    const string seed[]={"212312112151570242547744754574576",
                         "21312121212525147710244745475745757456",
                         "0256445474545574745547771272211112122217135"};
    Word last;
    for(int m=6;m<=8;++m) {
        Word basic;for(char c:seed[m-6])basic.push_back(c-'0');
        Word champ=basic;
        auto record=exact(champ);
        vector<Word> pool;
        if(!last.empty()) for(int k=0;k<8;++k)pool.push_back(lift(last));
        uint64_t iters=0;
        int runs=0;
        auto start=Clock::now();
        auto elapsed=[&](){return chrono::duration<double>(Clock::now()-start).count();};
        while(elapsed()<82 && record.first>=2*m+2) {
            Word w;
            int mode=ri(10);
            if(mode<3&&!pool.empty())w=pool[ri(pool.size())];
            else if(mode<7)w=champ;
            else {w=basic;shuffle(w.begin(),w.end(),gen);}
            if(mode<7 && runs)for(int k=ri(9);k>0;--k)mutate(w);
            const double bases[]={5,20,100,1500,100000};
            double B=bases[ri(5)], val=energy(w,B), bestval=val;
            Word basin=w;
            int steps=4000+ri(18000);
            double hot=0.16+0.65*uniform01(),cold=0.012+0.07*uniform01();
            double T=hot,cool=pow(cold/hot,1.0/steps);
            for(int t=0;t<steps;++t,T*=cool) {
                Word v=w;mutate(v);if(v==w)continue;
                double e=energy(v,B);++iters;
                if(e<=val || uniform01()<exp((val-e)/T)) {
                    w.swap(v);val=e;
                    if(e<bestval || t%257==0) {
                        auto d=exact(w);
                        if(d<record) {
                            record=d;champ=w;
                            if(d.first<2*m+2)break;
                        }
                        if(e<bestval) {basin=w;bestval=e;}
                    }
                }
            }
            if(pool.size()<18)pool.push_back(basin);else pool[ri(pool.size())]=basin;
            ++runs;
        }
        cout<<"RESULT "<<m<<" "<<record.first<<" "<<record.second<<" "<<text(champ)
            <<" "<<iters<<" "<<runs<<endl;
        last=champ;
        if(record.first<2*m+2)break;
    }
}
'''

def verify(m, word):
    w = list(map(int, word))
    n = len(w)
    assert Counter(w) == Counter({a: 1 if a in (0,3,6) else m for a in range(8)})
    def red(i,j): return (w[i]-w[j]) % 8 in (3,4,5)
    triangles = sum(red(i,j) and red(i,k) and red(j,k)
                    for i,j,k in combinations(range(n),3))
    # Count by exact length with the literal inward recurrence (no rolling sums).
    L, R = {}, {}
    histogram = Counter()
    for gap in range(1,n):
        for i in range(n-gap):
            j = i+gap
            if red(i,j): continue
            l,r = Counter({2:1}),Counter({2:1})
            for h in range(i+1,j):
                for t,c in R.get((h,j),{}).items(): l[t+1] += c
                for t,c in L.get((i,h),{}).items(): r[t+1] += c
            L[i,j],R[i,j] = l,r
            histogram.update(l)
    d = max(histogram)
    return triangles,d,histogram[d],histogram[2*m+2]

with tempfile.TemporaryDirectory() as tmp:
    cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    if cc is None:
        print("No C++ compiler; scoring previously generated interleavings only.")
        for m,w in enumerate(("212312112151570242547744754574576",
                              "21312121212525147710244745475745757456",
                              "0256445474545574745547771272211112122217135"),6):
            print(m,w,verify(m,w))
    else:
        exe = str(Path(tmp)/"search")
        subprocess.run([cc,"-x","c++","-","-std=c++17","-O3","-o",exe],
                       input=source,text=True,check=True)
        with subprocess.Popen([exe],stdout=subprocess.PIPE,text=True) as p:
            for line in p.stdout:
                print(line.strip(),flush=True)
                _,ms,ds,cs,w,_,_ = line.split()
                m = int(ms)
                tri,d,c,target_count = verify(m,w)
                assert (tri,d,c) == (0,int(ds),int(cs))
                print("Independent exact count: red MC3",tri,"maximum left AP",d,
                      "number of maxima",c,"number of target APs",target_count,flush=True)
            assert p.wait() == 0
```
