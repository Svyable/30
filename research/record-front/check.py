"""Independent finite regression; not a proof of unbounded cube."""
N = 24000
rows = [bytearray(N) for _ in range(129)]
rows[0][:] = b'\x01' * N
for t in range(N-1):
    rows[1][t+1] = 1-rows[1][t]
    for j in range(2, 129):
        rows[j][t+1] = rows[j][t] ^ (rows[j-1][t] | rows[j-2][t])
rec = []
for e in range(7):
    p = 2**e
    j = next(j for j in range(1,129) if rows[j][:-p] != rows[j][p:])
    rec.append(j)
    if not all(x != y for x,y in zip(rows[j][:-p],rows[j][p:])):
        raise ValueError("antiperiod")
if rec != [1,3,4,6,7,9,15]:
    raise ValueError("record depths")
blocks=samples=0
for a in range(4):
    for m in range(5):
        for q in (1,3,5,155):
            for t in (0,1,17,123,500):
                masks=set()
                for j in range(2**m):
                    s=t+q*2**a*j
                    masks.add(sum(rows[rec[a+i]][s]<<i for i in range(m)))
                    samples+=1
                if len(masks)!=2**m:
                    raise ValueError("cube")
                blocks+=1
print(rec,blocks,samples)
