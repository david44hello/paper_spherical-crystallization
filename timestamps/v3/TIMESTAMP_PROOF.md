# Cryptographic Timestamp Proof — paper_spherical-crystallization (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_spherical-crystallization (v3)`
- **Proof Package Generated:** `2026-12-24 04:42:29 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `90c4bc31cc182ee3b1be029b333a1cc72ba0c8c24800785ab3171b5c14f576f2`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 04:42:22 UTC** (signed by DigiCert, serial `0x956C5962B14A8624ECF8687D005F79C5`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 04:42 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `spherical_crystallization_v3.pdf` | 1,451,753 | `b39470f9049c2d6c9263a898a0faffb8c292fe1bdd6cdfcf781d0c78674148bf` |
| `spherical_crystallization_v3.tex` | 122,303 | `c2e0b5cf5d38dcbf731d8ff602b8cf62593bd6bd525be3090c648004984efc72` |
| `spherical_crystallization_v3_source.zip` | 1,865,837 | `a57a991f9c7b4c24f98be868d9c4f169d9b0b6c551dd1517684ad821abc8fcad` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `90c4bc31cc182ee3b1be029b333a1cc72ba0c8c24800785ab3171b5c14f576f2`) at **`2026-12-24 04:42:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `spherical_crystallization_v3.pdf.tsr` certifies `spherical_crystallization_v3.pdf` (SHA-256 `b39470f9049c2d6c9263a898a0faffb8c292fe1bdd6cdfcf781d0c78674148bf`) at **`2026-12-24 04:42:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `90c4bc31cc182ee3b1be029b333a1cc72ba0c8c24800785ab3171b5c14f576f2`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `spherical_crystallization_v3.pdf.ots` certifies `spherical_crystallization_v3.pdf` (SHA-256 `b39470f9049c2d6c9263a898a0faffb8c292fe1bdd6cdfcf781d0c78674148bf`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25586793
- **GitHub:** https://github.com/david44hello/paper_spherical-crystallization/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25586793`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_spherical-crystallization/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_spherical-crystallization`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_spherical-crystallization (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `spherical_crystallization_v3.pdf` and `spherical_crystallization_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
