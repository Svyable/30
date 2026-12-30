"""Check the deadline profiles independently from the Lean trace and masks."""
x, profiles = 1, [0] * 4096
tail_count = 0
for n in range(262144):
    if (n // 16384) % 2:
        profiles[n % 4096] = profiles[n % 4096] * 2 + ((x >> n) & 1)
        tail_count += 1
    x = x ^ ((x << 1) | (x << 2))
assert tail_count == 32 * 4096
assert len(set(profiles)) == 4096
print(f"{len(set(profiles))} distinct profiles, {tail_count} observations")
