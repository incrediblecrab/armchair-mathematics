```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="tenpair_"))
print("Workspace:", work, flush=True)
cc = shutil.which("g++") or shutil.which("clang++")
print("Compiler:", cc, flush=True)
if cc:
    src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
int pw[9], negv[2187], wt[2187];
uint16_t plusv[2187][2187];
void init(){
    pw[0]=1; for(int i=1;i<=8;i++)pw[i]=3*pw[i-1];
    for(int i=1;i<2187;i++){
        wt[i]=wt[i/3]+i%3;
        negv[i]=3*negv[i/3]+(3-i%3)%3;
    }
    for(int i=0;i<2187;i++)for(int j=0;j<2187;j++)
        plusv[i][j]=(i||j)?3*plusv[i/3][j/3]+(i%3+j%3)%3:0;
}
// Canonical multiplicity vector of the column multiset under GL(dim,3).
// At every level maximize the next two cosets' multiplicities lexicographically.
int freqv[2187];
string canonrec(const vector<int>& supp,const vector<int>& T,int dim){
    if((int)T.size()==pw[dim])return "";
    string best, tail;
    vector<vector<int>> next;
    for(int v:supp){
        if(find(T.begin(),T.end(),v)!=T.end())continue;
        string block; block.reserve(2*T.size());
        for(int w:{v,negv[v]})for(int u:T)
            block.push_back(char(freqv[plusv[w][u]]));
        if(!next.empty() && block<best)continue;
        if(next.empty() || block>best){best=block;next.clear();}
        vector<int> t=T;
        for(int w:{v,negv[v]})for(int u:T)t.push_back(plusv[w][u]);
        next.emplace_back(move(t));
    }
    assert(!next.empty());
    if((int)next[0].size()!=pw[dim])
        for(auto& t:next)tail=max(tail,canonrec(supp,t,dim));
    return best+tail;
}
string key(int r,const vector<int>& B){
    int d=B.size(), dim=min(r,d);
    vector<int> c;
    if(r<=d){
        for(int i=0;i<r;i++)c.push_back(pw[i]);
        c.insert(c.end(),B.begin(),B.end());
    }else{
        for(int i=0;i<d;i++)c.push_back(pw[i]);
        for(int i=0;i<r;i++){
            int v=0;
            for(int j=0;j<d;j++)v+=pw[j]*(negv[B[j]]/pw[i]%3);
            c.push_back(v);
        }
    }
    vector<int> supp;
    for(int x:c)if(freqv[x]++==0)supp.push_back(x);
    string out=string(1,char(freqv[0]))+canonrec(supp,{0},dim);
    for(int x:c)--freqv[x];
    return out;
}
void run(int r){
    vector<vector<int>> parents(1);
    for(int d=1;d<=10-r;d++){
        vector<vector<int>> kids;
        unordered_set<string> seen;
        for(auto B:parents){
            vector<int> sums(1,0);
            for(int b:B){
                int s=sums.size();
                for(int w:{b,negv[b]})for(int i=0;i<s;i++)
                    sums.push_back(plusv[w][sums[i]]);
            }
            vector<pair<int,int>> eq;
            for(int i=1;i<r;i++) for(int j=i-1;j>=0;j--){
                bool same=true;
                for(int b:B)if(b/pw[i]%3!=b/pw[j]%3){same=false;break;}
                if(same){eq.push_back({i,j});break;}
            }
            for(int v=0;v<pw[r];v++){
                bool ok=true;
                for(auto ij:eq)if(v/pw[ij.first]%3 < v/pw[ij.second]%3){ok=false;break;}
                if(!ok)continue;
                for(int i=0;i<(int)sums.size() && ok;i++)
                    for(int t=1;t<=2;t++){
                        int z=plusv[sums[i]][t==1?v:negv[v]];
                        int len=wt[i]+t+wt[negv[z]];
                        if(len==14||len==15){ok=false;break;}
                    }
                if(!ok)continue;
                B.push_back(v);
                if(seen.insert(key(r,B)).second)kids.push_back(B);
                B.pop_back();
            }
        }
        parents.swap(kids);
        cout<<"rank "<<r<<" pairs "<<r+d<<" classes "<<parents.size()<<endl;
    }
    ofstream out("r"+to_string(r)+".txt");
    for(auto& B:parents){for(int b:B)out<<b<<" ";out<<"\n";}
}
int main(int argc,char**argv){
    init();for(int i=1;i<argc;i++)run(atoi(argv[i]));
}
'''
    (work / "enum.cpp").write_text(src)
    subprocess.run([cc, "-O3", "-std=c++17", "enum.cpp", "-o", "enum"], cwd=work, check=True)
    subprocess.run(["./enum", "7", "6", "5", "4"], cwd=work, check=True, timeout=270)
```
