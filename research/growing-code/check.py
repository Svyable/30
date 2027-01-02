"""Exact packed-bit controls for the singleton right-code attack."""
N,P=300,32
L=N+P+1
offset=N+P+2
row=1<<offset
physical=[]; halves=[]
for n in range(N+P+1):
    physical.append(row)
    halves.append(row>>(offset+1))
    row=(row<<1)^(row|(row>>1))
def code(row,length):
    bits=[]
    for k in range((length+1)//2):
        a=(row>>k)&1
        b=(row>>(k+1))&1
        bits.extend((a,a|b))
        row=(row<<1)^(row|(row>>1))
    return bits[:length]
codes=[code(row,L) for row in halves]
pairs=hit=maximum=0
for n in range(N+1):
    for p in range(1,P+1):
        j=next((i for i,(a,b) in enumerate(zip(codes[n],codes[n+p])) if a!=b),L)
        pairs+=1
        hit+=int(j>=n+p+1)
        maximum=max(maximum,j)
direct=0
for n in range(26):
    row=halves[n]
    for t in range(26):
        for i in range(16):
            if ((row>>i)&1)!=((physical[n+t]>>(offset+1+i))&1):
                raise ValueError("driven-half correspondence")
            direct+=1
        u=(physical[n+t]>>offset)&1
        row=((row<<1)|u)^(row|(row>>1))
if (pairs,hit,maximum,direct)!=(9632,0,28,10816):
    raise ValueError("coverage")
print(pairs,hit,maximum,direct)
